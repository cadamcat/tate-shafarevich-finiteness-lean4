-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Trop
public import OAI.NumberTheory.RankCircuits.XTrop.Tactic
public import OAI.NumberTheory.EllipticRank.Rebase.MM

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

theorem log_close {g : Scale} {x y : ℝˢ} (xp : 0 < x) (yp : 0 < y)
    (i : g.Mod x⁻¹) (e : x =ₐ[g.v] y) :
    hlog x =ₐ[g.v] hlog y := by
  have h {u v : ℝˢ} (a : 0 < u) (b : 0 < v) : hlog u - hlog v ≤ (u-v) * v⁻¹ := by
    (suffices q0 : ∀ {u : ℝ}, 0 < u → ∀ {v : ℝ}, 0 < v → Real.log u - Real.log v ≤ (u - v) * v⁻¹ from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        have q17 := @instSubHy._proof_1 ℝ Real.instSub (hlog u) (hlog v)
        have q41 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q39 := (fun (q2 : ShelfModel.Sample → ℝ)
          (q3 : Rep q1 u q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ u _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :); have q38 := (fun (q8 : Reidx q1)
          (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage ℝ 0) :); have q36 := (fun
          (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q8.stage v q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ v _ q10 q12 q11 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :);
          have q35 := (fun (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample), 0 < q10 (q15.run i)) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ u _ (fun i => q2 (q8.run (q15.run i)))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 u) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog u) _
          (fun i => Real.log (q2 (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ v _ (fun i => q10 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
          (Rep.reidx q11 q15) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 v) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog v) _ (fun i => Real.log (q10 (q15.run i))) q20 q22 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog u - hlog v) _ (fun i => Real.log (q2 (q8.run (q15.run i))) - Real.log (q10 (q15.run i))) (@Transfer.Prog.models_empty q15.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q23) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub u v) _ (@Transfer.Prog.models_push _ _ _ q4 _ v _ _ q18 (Rep.reidx q11 q15)) :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (u - v) _ (fun i => q2 (q8.run (q15.run i)) - q10 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instInvHy._proof_1 ℝ Real.instInv v) _ q21 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (v⁻¹) _ (fun i => (q10 (q15.run i))⁻¹) q26 q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℝ Real.instMul (u - v) (v⁻¹)) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ ((u - v) * v⁻¹) _ (fun i => (q2 (q8.run (q15.run i)) - q10 (q15.run i)) * (q10 (q15.run i))⁻¹) q24 q29 :);
          have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q33 := (fun (q32 : ShelfModel.Sample) => q0 (q9 (q15.run q32)) (q16 q32) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q31 q33) :) :);
          (Transfer.dischargeProof _ _ _ b _ q14 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q36 :) :); (Transfer.dischargeProof _ _ _ a _ q7 q38 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q39 :)
        exact Transfer.doneClose _ _ q41); clear u v a b; intro u a v b)
    rw [← Real.log_div a.ne' b.ne',sub_mul,mul_inv_cancel₀ b.ne',← div_eq_mul_inv]
    exact Real.log_le_sub_one_of_pos (div_pos a b)
  have j : g.Mod y⁻¹ := by (set_option backward.isDefEq.respectTransparency false in
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q6 := Tropic.Step.two q4
                            have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) (Tropic.Step.one q4) (x - y)) (Iff.refl (¬Grow (Scale.v g) 1 (x - y))) e
                            let q9 := Tropic.Step.zero q4
                            have q13 := fun (q8 : Tropic.Good q4 false false y) => have q10 := (Iff.mpr (Tropic.Step.inv_good q4 y (y⁻¹) rfl false false) q8 :); have q11 := (Iff.mp (Tropic.Step.inv_good q4 y (y⁻¹) rfl true true)
                              (Tropic.Step.of_zero q4 (y⁻¹) true q10) :); (@Iff.mp (0 < y) (¬Tropic.Good q4 true true y) (Tropic.Op.ltNot q4 q9 y) yp q11 :)
                            have q14 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => x - y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => x)) (Tropic.fork q4 3 (fun h => x⁻¹)
                              (Tropic.fork q4 4 (fun h => y) fun h => y⁻¹)) }) 4 y 11 rfl rfl
                            have q15 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => x - y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => x)) (Tropic.fork q4 3 (fun h => x⁻¹)
                              (Tropic.fork q4 4 (fun h => y) fun h => y⁻¹)) }) 5 (y⁻¹) 11 rfl rfl
                            have q16 := Tropic.Mag.ofInv _ _ _ _ q14 _ _ q15 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (y⁻¹)) q13
                            have q17 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q16)
                            have q22 := fun (q18 : Tropic.Good q4 false false x) => have q19 := (Iff.mpr (Tropic.Step.inv_good q4 x (x⁻¹) rfl false false) q18 :); have q20 := (Iff.mp (Tropic.Step.inv_good q4 x (x⁻¹) rfl true true)
                              (Tropic.Step.of_zero q4 (x⁻¹) true q19) :); (@Iff.mp (0 < x) (¬Tropic.Good q4 true true x) (Tropic.Op.ltNot q4 q9 x) xp q20 :)
                            have q23 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => x - y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => x)) (Tropic.fork q4 3 (fun h => x⁻¹)
                              (Tropic.fork q4 4 (fun h => y) fun h => y⁻¹)) }) 2 x 11 rfl rfl
                            have q24 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => x - y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => x)) (Tropic.fork q4 3 (fun h => x⁻¹)
                              (Tropic.fork q4 4 (fun h => y) fun h => y⁻¹)) }) 3 (x⁻¹) 11 rfl rfl
                            have q25 := Tropic.Mag.ofInv _ _ _ _ q23 _ _ q24 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (x⁻¹)) q22
                            have q26 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ q25
                            have q29 := fun (q27 : Tropic.Good q4 false false x⁻¹) => @Iff.mp (0 < x) (¬Tropic.Good q4 true true x) (Tropic.Op.ltNot q4 q9 x) xp (@Iff.mp _ _ (Tropic.Step.inv_good q4 x (x⁻¹) rfl true true)
                              (@Tropic.Step.of_zero q4 _ _ q27))
                            have q30 := Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (@Tropic.spot_intro q4 _ 1 _ 11 rfl rfl) i q29 (Tropic.Mag.rootMark q4 (Scale.v g))
                            have q33 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => x - y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => x)) (Tropic.fork q4 3 (fun h => x⁻¹)
                              (Tropic.fork q4 4 (fun h => y) fun h => y⁻¹)) }) 1 (Tropic.Step.one q4) 11 rfl rfl
                            have q34 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => x - y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => x)) (Tropic.fork q4 3 (fun h => x⁻¹)
                              (Tropic.fork q4 4 (fun h => y) fun h => y⁻¹)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))))
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
                            have q37 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => x - y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => x)) (Tropic.fork q4 3 (fun h => x⁻¹)
                              (Tropic.fork q4 4 (fun h => y) fun h => y⁻¹)) }) 0 (x - y) 11 rfl rfl
                            have q43 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q33))
                            have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q43 2) _ q26
                            have q46 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => x - y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => x)) (Tropic.fork q4 3 (fun h => x⁻¹)
                              (Tropic.fork q4 4 (fun h => y) fun h => y⁻¹)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
                            have q48 := fun (q1 : ¬Scale.Mod g y⁻¹) => have q36 := (fun (q5 : Tropic.Cmp q4 q6 x y) => have q31 := (Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.weak q4 _ _ q6 x _ q23 y _ q14 q5 q22
                              (@Tropic.Mag.twoMark q4 _)) :); have q32 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q17 _ q26) _ q31 :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q15 q1
                              (Tropic.Step.cmp_z _ _ _ _ q7) _ q32 q34 :); (Tropic.Mag.finish _ _ q35 :) :); have q41 := (fun (q2 : ¬Tropic.Promo q4 true x (x - y)) => have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 11 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q36) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q37 q2) :); have q39 := (Tropic.Lin.plus _ _ _ _ _
                              (@Tropic.Lin.ofZero q4 _ _ x _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) y _ (@Tropic.spot_intro q4 _ 4 y 11 rfl rfl) x _ (@Tropic.spot_intro q4 _ 2 x 11 rfl rfl)
                              (@Tropic.Op.subRow q4 x y))) _ q38 :); (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => x - y) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => x))
                                                                                                (Tropic.fork q4 3 (fun h => x⁻¹) (Tropic.fork q4 4 (fun h => y) fun h => y⁻¹)) }) true x true (Tropic.Pack.spot (Nat.pow 11 2))
                              (@Tropic.spot_intro q4 _ 2 x 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q39 0 (@Tropic.checked q4 _ _ 11 rfl rfl) (@Iff.mp _ _
                              (Tropic.Op.ltNot q4 q9 x) xp) :) :); have q42 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q41) :); have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.plus q4 _ _ _ q30 _
                              (@Tropic.Mag.weak q4 _ _ q6 x _ q23 _ _ q37 q42 q22 (@Tropic.Mag.twoMark q4 _))) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q33 q7 (Tropic.Step.cmp_link _ q6 _ _ q42 q22) _ q45 q46 :);
                              (Tropic.Mag.finish _ _ q47 :)
                            exact Classical.byContradiction q48)
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := hlog x - hlog y
   let q7 := y - x
   let q8 := q7 * x⁻¹
   let q10 := Tropic.Op.sub q4 (hlog y - hlog x) q8
   let q11 := (x - y) * y⁻¹
   let q12 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q6) fun h => q10)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => x - y) fun h => y)
                                      (Tropic.fork q4 5 (fun h => x) fun h => q7))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h => Tropic.Step.one q4) fun h => x⁻¹) (Tropic.fork q4 9 (fun h => hlog y) fun h => hlog x))
     (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Tropic.Op.sub q4 q6 q11) fun h => q11) (Tropic.fork q4 13 (fun h => hlog y - hlog x) fun h => y⁻¹))) }
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 3 (x - y) 17 rfl rfl) _ _ (Tropic.spot_intro q4 q12 4 y 17 rfl rfl) _ _ (Tropic.spot_intro q4 q12 5 x 17 rfl rfl) (Tropic.Op.subRow q4 x y)
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 6 q7 17 rfl rfl) _ _ (Tropic.spot_intro q4 q12 5 x 17 rfl rfl) _ _ (Tropic.spot_intro q4 q12 4 y 17 rfl rfl) (Tropic.Op.subRow q4 y x)
   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
   have q21 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v g) (Tropic.Step.one q4) (x - y)) (Iff.refl (¬Grow (Scale.v g) 1 (x - y))) e
   have q28 := Tropic.spot_intro q4 q12 7 (Tropic.Step.one q4) 17 rfl rfl
   have q29 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q28)
   have q32 := Tropic.Mag.ofUnit _ _ (Scale.v g) _ q29
   let q34 := Tropic.Step.zero q4
   have q36 := fun (q33 : Tropic.Good q4 false false x⁻¹) => @Iff.mp (0 < x) (¬Tropic.Good q4 true true x) (Tropic.Op.ltNot q4 q34 x) xp (@Iff.mp _ _ (@Tropic.Step.inv_good q4 x _ rfl _ _) (@Tropic.Step.of_zero q4 _ _ q33))
   have q37 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 8 (x⁻¹) 17 rfl rfl) _ _ q28 i q36 (Tropic.Mag.rootMark q4 (Scale.v g))
   have q40 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 7))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot
     (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))))) 17 rfl rfl
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.radd q4 q12 q6 _ (Tropic.spot_intro q4 q12 1 q6 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 9 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 10 _ 17 rfl rfl)
     (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 11 _ 17 rfl rfl) q11 _ (@Tropic.spot_intro q4 q12 12 q11 17 rfl rfl) q6 _ (Tropic.spot_intro q4 q12 1 q6 17 rfl rfl)
     (@Tropic.Op.subRow q4 q6 q11))) _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 13 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 10 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 9 _ 17 rfl rfl)
     (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.radd q4 q12 q10 _ (Tropic.spot_intro q4 q12 2 q10 17 rfl rfl) q8 _ (@Tropic.spot_intro q4 q12 0 q8 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 13 _ 17 rfl rfl) (@Tropic.Op.subRow q4 _ q8)))
   have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 1 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q12 9 (hlog y) 17 rfl rfl) _ _ (Tropic.spot_intro q4 q12 10 (hlog x) 17 rfl rfl) (Tropic.Op.subRow q4 (hlog x) (hlog y))
   have q49 := Tropic.Lin.rzPlus _ _ _ q48 _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 13 _ 17 rfl rfl) _ _ (Tropic.spot_intro q4 q12 10 (hlog x) 17 rfl rfl) _ _ (Tropic.spot_intro q4 q12 9
     (hlog y) 17 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.radd q4 q12 q10 _ (Tropic.spot_intro q4 q12 2 q10 17 rfl rfl) q8 _ (@Tropic.spot_intro q4 q12 0 q8 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 13 _ 17 rfl rfl)
     (@Tropic.Op.subRow q4 _ q8)))
   have q63 := fun (q61 : Tropic.Good q4 false false y⁻¹) => @Iff.mp (0 < y) (¬Tropic.Good q4 true true y) (Tropic.Op.ltNot q4 q34 y) yp (@Iff.mp _ _ (@Tropic.Step.inv_good q4 y _ rfl _ _) (@Tropic.Step.of_zero q4 _ _ q61))
   have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 14 (y⁻¹) 17 rfl rfl) _ _ q28 j q63 (Tropic.Mag.rootMark q4 (Scale.v g))
   have q71 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q6 q11)) (Tropic.Op.leSub q4 q6 q11) (h xp yp)
   have q72 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q4 q12 11 _ 17 rfl rfl) q71
   have q76 := @Iff.mp _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 (hlog y - hlog x) q8) (h yp xp)
   have q84 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q86 := fun (q1 : ¬AlmostEq (Scale.v g) (hlog x) (hlog y)) => have q20 := (fun (q19 : ¬Tropic.Cmp q4 (Scale.v g) (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ (Tropic.spot_intro q4 q12 1 q6 17 rfl rfl) (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21)
     (Tropic.Mag.rootMark q4 (Scale.v g)) :); have q42 := (fun (q2 : Tropic.Cmp q4 q5 q6 q8) => have q24 := (fun (q18 : Tropic.Good q4 false false q7) => Tropic.Step.cmp_link _ _ _ _ q2 q22 (Tropic.Step.prod_left q4 q7 (x⁻¹) q8 rfl q18) :);
     have q26 := (fun (q9 : ¬Tropic.Cmp q4 q5 q7 (x - y)) => have q16 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q12 3 (x - y) 17 rfl rfl) q9 :); have q17 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q7 _ q15) (Tropic.Pack.spot (Nat.pow 17 3)) q16 :); (Tropic.Lin.finish q4 q12 false q7 true (Tropic.Pack.spot (Nat.pow 17 6)) (@Tropic.spot_intro q4 _ 6 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.spot (Nat.pow 17 3))) q17 0 (@Tropic.checked q4 q12 _ 17 rfl rfl) q24 :) :);
     have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q24 :); have q31 := (Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.ofUnit q4 q12 _ _ (@Tropic.Mag.ofMul q4 q12 q7 _ (Tropic.spot_intro q4 q12 6 q7 17 rfl rfl) _ _
     (@Tropic.spot_intro q4 q12 8 _ 17 rfl rfl) q8 _ (@Tropic.spot_intro q4 q12 0 q8 17 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q5 q6 q8 q2 q22))) :); have q38 := (Tropic.Mag.plus _ _ _ _ q37 _ (@Tropic.Mag.plus q4 q12 _ _
     (@Tropic.Mag.weak q4 q12 _ q5 q6 _ (Tropic.spot_intro q4 q12 1 q6 17 rfl rfl) q8 _ (@Tropic.spot_intro q4 q12 0 q8 17 rfl rfl) q2 q22 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q12 _ q5 q7 _
     (Tropic.spot_intro q4 q12 6 q7 17 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 (x - y) 17 rfl rfl) (Classical.byContradiction q26) q24 (@Tropic.Mag.twoMark q4 _))) :); have q39 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q32 _ q31) _ q38 :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 3 (x - y) 17 rfl rfl) _ _ q28 q21 q27 _ q39 q40 :); (Tropic.Mag.finish _ _ q41 :) :);
     have q50 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q12 0 q8 17 rfl rfl) q42 :); have q55 := (fun (q47 : ¬Tropic.Cmp q4 q5 q6 q10) => have q51 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q4 q12 2 q10 17 rfl rfl) q47 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q51 :);
     have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q49) _ q52 :); (Tropic.Lin.finish q4 q12 false q6 false (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q4 q12 1 q6 17 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) q53 0
     (@Tropic.checked q4 q12 _ 17 rfl rfl) q22 :) :); have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q22 :); have q68 := (fun (q45 : Tropic.Promo q4 true q10 q11) => have q59 := (fun
     (q46 : Tropic.Good q4 false false (x - y)) => have q57 := (Tropic.Step.prod_left q4 (x - y) (y⁻¹) q11 rfl q46 :); (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q45) q56 q57 :) :);
     have q60 := (Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.ofUnit q4 q12 _ _ (@Tropic.Mag.ofMul q4 q12 _ _ (Tropic.spot_intro q4 q12 3 (x - y) 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 14 _ 17 rfl rfl) q11 _
     (Tropic.spot_intro q4 q12 12 q11 17 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q5 q10 q11 (Tropic.Step.promo_cmp _ _ _ _ q45) q56))) :); have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.plus q4 q12 _ _
     (@Tropic.Mag.weak q4 q12 _ q5 q6 _ (Tropic.spot_intro q4 q12 1 q6 17 rfl rfl) q10 _ (Tropic.spot_intro q4 q12 2 q10 17 rfl rfl) (Classical.byContradiction q55) q22 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q12 _ q5 q10 _
     (Tropic.spot_intro q4 q12 2 q10 17 rfl rfl) q11 _ (Tropic.spot_intro q4 q12 12 q11 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q45) q56 (@Tropic.Mag.twoMark q4 _))) :); have q66 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q32 _ q60) _ q65 :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 3 (x - y) 17 rfl rfl) _ _ q28 q21 q59 _ q66 (@Tropic.checked q4 q12 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q67 :) :); have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q12 12 q11 17 rfl rfl) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q44) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 12))) q69 :); have q78 := (fun (q75 : Tropic.Good q4 true false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q22 (Tropic.Step.sign_zero _ _ q75 q76) :); have q80 := (fun
     (q43 : ¬Tropic.Promo q4 true q10 q8) => have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q8 17 rfl rfl) q43 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))) q72
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q73 :); (Tropic.Lin.finish q4 q12 true q10 false (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q4 q12 2 q10 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Pack.spot (Nat.pow 17 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13)))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q74) 0
     (@Tropic.checked q4 q12 _ 17 rfl rfl) q78 :) :); have q81 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80) :); have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q6 17 rfl rfl) _ _
     (Tropic.spot_intro q4 q12 2 q10 17 rfl rfl) (Classical.byContradiction q55) q22 (Tropic.Mag.rootMark q4 q5) :); have q83 := (Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q12 2 q10 17 rfl rfl) _ _
     (Tropic.spot_intro q4 q12 0 q8 17 rfl rfl) q81 q56 (Tropic.Mag.rootMark q4 q5) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q8 17 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q6 17 rfl rfl) q42
     (Tropic.Step.cmp_link _ q5 _ _ q81 q56) _ (Tropic.Mag.plus _ _ _ _ q82 _ q83) q84 :); (Tropic.Mag.finish _ _ q85 :)
   exact Classical.byContradiction q86)

theorem inv_close {g : Scale} {x y : ℝˢ} (e : x =ₐ[g.v] y) (xp : 0 < x) (i : g.Mod x⁻¹) :
    x⁻¹ =ₐ[g.v] y⁻¹ := by (set_option backward.isDefEq.respectTransparency false in
                           let q2 := fixed ℝ
                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q5 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                           let q9 := Tropic.Step.two q5
                           let q10 := x⁻¹ - y⁻¹
                           let q11 := Tropic.Op.mul q5 y⁻¹ x⁻¹
                           let q12 := Tropic.Op.mul q5 (x - y) q11
                           let q14 := Tropic.Step.one q5
                           have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           have q19 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
                           have q20 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q19 rfl
                           have q21 := Tropic.X.NF.scale q5 q14 2 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (NSA.Obj.El q2)
                             (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q20
                           have q24 := fun (q16 : ¬Tropic.Cmp q5 q9 2 q14) => have q18 := (Tropic.X.D.small _ false _ false q14 _ (Tropic.X.NF.one q5) q16 :); have q22 := (Tropic.X.D.donePos _ _ _ _
                             (Tropic.X.D.scale _ _ _ _ _ _ _ _ q18 q20) q21 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q22) :)
                           have q27 := fun (q25 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q25)
                           have q28 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q27
                           let q29 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (y⁻¹) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
                           have q30 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q29
                           have q31 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) (x⁻¹) _ _ _ 1 q30
                           have q32 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                           have q33 := Tropic.X.NF.mul _ _ _ q11 _ _ _ rfl (Tropic.X.NF.atom q5 (y⁻¹)) (Tropic.X.NF.atom q5 (x⁻¹)) q32
                           have q34 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q29
                           have q35 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) y _ _ _ 1 q34
                           have q36 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) (x⁻¹) _ _ _ 1 q35
                           have q37 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q36 rfl
                           have q38 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1) q29)
                           have q39 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) x _ _ _ 1 q38
                           have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                           have q41 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) x (nat_lit 1)
                             (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1) q29))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹)
                             (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) y (nat_lit 1) q29)))
                           have q42 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q40 q37 q41
                           have q43 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) y (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                             (⟨1, 0, 0⟩) rfl
                           have q44 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) x (nat_lit 1)
                             (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))))
                           have q45 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q43 q44
                           have q46 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 x y) (Tropic.X.NF.atom q5 x) (Tropic.X.NF.atom q5 y) q45
                           have q47 := Tropic.X.NF.mul _ (x - y) _ q12 _ _ _ (@Eq.refl (NSA.Obj.El q2) q12) q46 q33 q42
                           have q48 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
                           have q49 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) y
                             (nat_lit 1) q29)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q50 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) x (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹)
                             (nat_lit 1) q29)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q51 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q49 q50 q48
                           have q53 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5)))
                           have q54 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q53 rfl
                           have q55 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) y (nat_lit 1) q29)
                           have q56 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) (x⁻¹) _ _ _ 1 q55
                           have q57 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                           have q58 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1)
                             (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1)
                             (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) y (nat_lit 1) q29)))
                           have q59 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q54 q57 q58
                           have q60 := @Eq.refl (NSA.Obj.El q2) (@Tropic.Op.mul q5 (Tropic.Op.sub q5 (Tropic.Op.mul q5 y y⁻¹) q14) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2)
                             (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5)))))
                           have q61 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                           have q62 := Tropic.X.NF.mul _ y _ (Tropic.Op.mul q5 y y⁻¹) _ _ _ rfl (Tropic.X.NF.atom q5 y) (Tropic.X.NF.atom q5 (y⁻¹)) q61
                           have q63 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q64 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) y (nat_lit 1) q29))
                           have q65 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q63 q64
                           have q66 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Tropic.Op.mul q5 y y⁻¹) q14) q62 (Tropic.X.NF.one q5) q65
                           have q67 := @Eq.refl (NSA.Obj.El q2) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
                             (Tropic.X.NF.setup q5))))
                           have q72 := fun (q68 : Tropic.Good q5 false false x) => have q69 := (Iff.mpr (Tropic.Step.inv_good q5 x (x⁻¹) rfl false false) q68 :); have q70 := (Iff.mp (Tropic.Step.inv_good q5 x (x⁻¹) rfl true true)
                             (Tropic.Step.of_zero q5 (x⁻¹) true q69) :); (@Iff.mp (0 < x) (¬Tropic.Good q5 true true x) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) x) xp q70 :)
                           have q76 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                             (⟨1, 0, 0⟩) rfl
                           have q77 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) y
                             (nat_lit 1) q29)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q78 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q77 q76 q48
                           have q79 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) x _ _ _ 1 q53
                           have q80 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
                           have q81 := Tropic.X.NF.mul _ x _ (Tropic.Op.mul q5 x x⁻¹) _ _ _ rfl (Tropic.X.NF.atom q5 x) (Tropic.X.NF.atom q5 (x⁻¹)) q80
                           have q82 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) x (nat_lit 1)
                             (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5)))))
                           have q83 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q63 q82
                           have q84 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Tropic.Op.mul q5 x x⁻¹) q14) q81 (Tropic.X.NF.one q5) q83
                           have q85 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q34 rfl
                           have q86 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) (x⁻¹) _ _ _ 1 q34
                           have q87 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) x _ _ _ 1 q86
                           have q88 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 rfl
                           have q89 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q29) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩)
                             (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) x (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1) q29)))
                           have q90 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q85 q88 q89
                           have q91 := Tropic.X.clearEq q5 x (x⁻¹) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q29) rfl q72
                           have q92 := Tropic.X.D.good _ _ q10 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q84 rfl q90) q91
                           have q93 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1)
                             (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) y (nat_lit 1) q29))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q29)
                           have q94 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1)
                             (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) x (nat_lit 1)
                             (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1) q29)))
                           have q95 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                             (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) y (nat_lit 1) q29))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q29))
                             (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) x (nat_lit 1)
                             (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1) q29))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹)
                             (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5)))))
                           have q96 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q93 q94 q95
                           have q98 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q29) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩)
                             (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))))
                           have q99 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q29)
                           have q100 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q77 q99
                           have q101 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1)
                             (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))))
                           have q102 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) x (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹)
                             (nat_lit 1) q29)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q103 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q102 q101
                           have q104 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q100 q103 q98
                           have q105 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q106 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q105 q101
                           have q107 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (x⁻¹) (y⁻¹)) (Tropic.X.NF.atom q5 (x⁻¹)) (Tropic.X.NF.atom q5 (y⁻¹)) q106
                           have q114 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => x - y) fun h => q14) (Tropic.fork q5 2 (fun h => x) fun h => x⁻¹)) (Tropic.fork q5 5
                             (Tropic.fork q5 4 (fun h => y) fun h => y⁻¹) (Tropic.fork q5 6 (fun h => q10) (Tropic.fork q5 7 (fun h => q11) fun h => q12))) }) 1 q14 25 rfl rfl
                           have q115 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q114)
                           have q116 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v g) _ q115) 2
                           have q117 := Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofInv q5 _ x _ (@Tropic.spot_intro q5 _ 2 x 25 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 25 rfl rfl) rfl q72))
                           have q118 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => x - y) fun h => q14) (Tropic.fork q5 2 (fun h => x) fun h => x⁻¹)) (Tropic.fork q5 5
                             (Tropic.fork q5 4 (fun h => y) fun h => y⁻¹) (Tropic.fork q5 6 (fun h => q10) (Tropic.fork q5 7 (fun h => q11) fun h => q12))) }) 4 y 25 rfl rfl
                           have q119 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => x - y) fun h => q14) (Tropic.fork q5 2 (fun h => x) fun h => x⁻¹)) (Tropic.fork q5 5
                             (Tropic.fork q5 4 (fun h => y) fun h => y⁻¹) (Tropic.fork q5 6 (fun h => q10) (Tropic.fork q5 7 (fun h => q11) fun h => q12))) }) 5 (y⁻¹) 25 rfl rfl
                           have q125 := fun (q123 : Tropic.Good q5 false false x⁻¹) => @Iff.mp (0 < x) (¬Tropic.Good q5 true true x) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) x) xp (@Iff.mp _ _ (Tropic.Step.inv_good q5 x
                             (x⁻¹) rfl true true) (@Tropic.Step.of_zero q5 _ _ q123))
                           have q126 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 25 rfl rfl) _ _ q114 i q125 (Tropic.Mag.rootMark q5 (Scale.v g))
                           have q131 := Tropic.Mag.times _ _ _ _ q126 2
                           have q134 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => x - y) fun h => q14) (Tropic.fork q5 2 (fun h => x) fun h => x⁻¹)) (Tropic.fork q5 5
                             (Tropic.fork q5 4 (fun h => y) fun h => y⁻¹) (Tropic.fork q5 6 (fun h => q10) (Tropic.fork q5 7 (fun h => q11) fun h => q12))) }) 0 (x - y) 25 rfl rfl
                           have q135 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => x - y) fun h => q14) (Tropic.fork q5 2 (fun h => x) fun h => x⁻¹)) (Tropic.fork q5 5
                             (Tropic.fork q5 4 (fun h => y) fun h => y⁻¹) (Tropic.fork q5 6 (fun h => q10) (Tropic.fork q5 7 (fun h => q11) fun h => q12))) }) 7 q11 25 rfl rfl
                           have q136 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => x - y) fun h => q14) (Tropic.fork q5 2 (fun h => x) fun h => x⁻¹)) (Tropic.fork q5 5
                             (Tropic.fork q5 4 (fun h => y) fun h => y⁻¹) (Tropic.fork q5 6 (fun h => q10) (Tropic.fork q5 7 (fun h => q11) fun h => q12))) }) 8 q12 25 rfl rfl
                           have q144 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v g) q14 (x - y)) (Iff.refl (¬Grow (Scale.v g) 1 (x - y))) e
                           have q145 := Tropic.checked q5 ({ base := 25, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => x - y) fun h => q14) (Tropic.fork q5 2 (fun h => x) fun h => x⁻¹)) (Tropic.fork q5 5
                             (Tropic.fork q5 4 (fun h => y) fun h => y⁻¹) (Tropic.fork q5 6 (fun h => q10) (Tropic.fork q5 7 (fun h => q11) fun h => q12))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) 2) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 25 6))))))))) 25 rfl rfl
                           have q149 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) y (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                             (⟨0, 1, 0⟩) rfl
                           have q150 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) x (nat_lit 1)
                             (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))))
                           have q151 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q43 q150
                           have q152 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                             (⟨0, 1, 0⟩) rfl
                           have q153 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q152 q43 q48
                           have q156 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                             (⟨1, 0, 0⟩) rfl
                           have q162 := Tropic.checked q5 ({ base := 25, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => x - y) fun h => q14) (Tropic.fork q5 2 (fun h => x) fun h => x⁻¹)) (Tropic.fork q5 5
                             (Tropic.fork q5 4 (fun h => y) fun h => y⁻¹) (Tropic.fork q5 6 (fun h => q10) (Tropic.fork q5 7 (fun h => q11) fun h => q12))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) 2) (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) 25 rfl rfl
                           have q164 := fun (q1 : ¬AlmostEq (Scale.v g) x⁻¹ y⁻¹) => have q15 := (fun (q13 : ¬Tropic.Cmp q5 (Scale.v g) q14 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q111 := (Tropic.Step.cmp_link _ _ _ _
                             (Classical.byContradiction q15) q28 :); have q147 := (fun (q6 : Tropic.Promo q5 true x y) => have q73 := (Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q6) q72 :);
                             have q74 := (Tropic.X.clearEq q5 y (y⁻¹) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (x⁻¹) (nat_lit 1) (@Cash.Proof.eps
                             (NSA.Obj.El q2) (Tropic.X.NF.setup q5)))) rfl q73 :); have q75 := (Tropic.X.D.good _ false q10 true _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ q60 q66 q67 q59) q74 :); have q97 := (Tropic.X.D.plus _ _ _ _ _ _
                             (Tropic.X.D.negate _ _ _ _ _ q75 q78) q92 q96 :); have q110 := (fun (q8 : ¬Tropic.Cmp q5 q9 q10 q12) => have q52 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q47 q8) q51 :);
                             have q108 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q52 q97 q104) q107 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q28 q108 :) :); have q113 := (fun
                             (q7 : Tropic.Good q5 false false (x - y)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q111 (Tropic.Step.prod_left q5 (x - y) q11 q12 rfl q7) :);
                             have q120 := (Tropic.Mag.ofInv _ _ _ _ q118 _ _ q119 (@Eq.refl (NSA.Obj.El q2) (y⁻¹)) q73 :); have q121 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q120) :);
                             have q122 := (Tropic.Mag.plus _ _ _ _ q121 _ (@Tropic.Mag.weak q5 _ _ _ q14 _ q114 q10 _ (@Tropic.spot_intro q5 _ 6 q10 25 rfl rfl) (Classical.byContradiction q15) q28 (@Tropic.Mag.rootMark q5 _)) :);
                             have q129 := (fun (q127 : Tropic.Good q5 false false y⁻¹) => Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q6) q72 (@Iff.mp _ _ (@Tropic.Step.inv_good q5 y _ (@Eq.refl (NSA.Obj.El q2)
                             (y⁻¹)) _ _) q127) :); have q130 := (Tropic.Mag.ofMul _ _ _ _ q119 _ _ (@Tropic.spot_intro q5 _ 3 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 7 q11 25 rfl rfl) rfl (Tropic.Step.prod_nz _ _ _ q11 rfl q129 q125) :);
                             have q132 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ q130 :); have q133 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q111 :); have q137 := (Tropic.Mag.ofMul _ _ _ _ q134 _ _ q135 _ _ q136
                             (@Eq.refl (NSA.Obj.El q2) q12) q133 :); have q138 := (Tropic.Mag.weak _ _ _ q9 _ _ (@Tropic.spot_intro q5 _ 2 x 25 rfl rfl) _ _ q118 (Tropic.Step.promo_cmp _ _ _ _ q6) q72 (Tropic.Mag.twoMark q5 (Scale.v g)) :);
                             have q139 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 6 q10 25 rfl rfl) _ _ q136 (Classical.byContradiction q110) q111 (Tropic.Mag.twoMark q5 (Scale.v g)) :); have q140 := (Tropic.Mag.ofUnit q5
                             ({ base := 25, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => x - y) fun h => q14) (Tropic.fork q5 2 (fun h => x) fun h => x⁻¹)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => y) fun h =>
                             y⁻¹) (Tropic.fork q5 6 (fun h => q10) (Tropic.fork q5 7 (fun h => q11) fun h => q12))) }) (Scale.v g) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 7)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) q137 :); have q141 := (Tropic.Mag.plus q5
                             ({ base := 25, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => x - y) fun h => q14) (Tropic.fork q5 2 (fun h => x) fun h => x⁻¹)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => y) fun h =>
                             y⁻¹) (Tropic.fork q5 6 (fun h => q10) (Tropic.fork q5 7 (fun h => q11) fun h => q12))) }) (Scale.v g) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 25 2)))) q138 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) q139 :); have q142 := (Tropic.Mag.plus _ _ _ _
                             (Tropic.Mag.plus _ _ _ _ q131 _ q132) _ (Tropic.Mag.plus _ _ _ _ q140 _ q141) :); have q143 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q117 _ q122) _ q142 :);
                             have q146 := (Tropic.Mag.forceOut _ _ _ _ _ _ q134 _ _ q114 q144 q113 _ q143 q145 :); (Tropic.Mag.finish _ _ q146 :) :); have q148 := (Tropic.X.D.lack q5 x true y (@Cash.Proof.leaf (NSA.Obj.El q2)
                             (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) y (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 y) q147 :);
                             have q159 := (fun (q3 : ¬Tropic.Promo q5 true x (x - y)) => have q154 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 x _ _ _ q46 q3) q153 :); have q155 := (Tropic.X.D.plus _ _ _ _ _ _
                             (Tropic.X.D.negate _ _ _ _ _ q148 q149) q154 q151 :); have q157 := (Tropic.X.D.doneNeg _ _ _ _ _ q155 (Tropic.X.NF.atom q5 x) q156 :); (@Iff.mp (0 < x) (¬Tropic.Good q5 true true x) (Tropic.Op.ltNot q5
                             (Tropic.Step.zero q5) x) xp q157 :) :); have q160 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q159) :); have q161 := (Tropic.Mag.plus _ _ _ _ q117 _ (@Tropic.Mag.plus q5 _ _ _ q126 _
                             (@Tropic.Mag.weak q5 _ _ q9 x _ (@Tropic.spot_intro q5 _ 2 x 25 rfl rfl) _ _ q134 q160 q72 (Tropic.Mag.twoMark q5 (Scale.v g)))) :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _ q134 _ _ q114 q144
                             (Tropic.Step.cmp_link _ q9 _ _ q160 q72) _ q161 q162 :); (Tropic.Mag.finish _ _ q163 :)
                           exact Classical.byContradiction q164)

namespace Params
variable {z : Params} {s t : Slot}

/-- Close live slots of appreciable width. -/
structure Peer (z : Params) (s t : Slot) : Prop where
  left : z.Live s
  right : z.Live t
  pos : 1 ≼ₐ[z.G.v] s.mu
  near_a : s.a =ₐ[z.G.v] t.a
  near_b : s.b =ₐ[z.G.v] t.b
  near_t : s.t =ₐ[z.G.v] t.t

namespace Peer
variable (h : z.Peer s t)
include h

theorem ell : s.ell =ₐ[z.G.v] t.ell := by
  rcases h with ⟨_,_,_,a,b,_⟩
  have e (s : Slot) : s.ell = hlog (s.b/s.a) := by (suffices q0 : ∀ (s : Stamp), Band.ell s.toBand = Real.log (s.b / s.a) from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       have q8 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (Slot.b s) (Slot.a s)
                                                       have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                                                         (fixed Stamp) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q4 :); have q6 := (Transfer.Prog.models_push _
                                                         (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q2 i).toBand) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1
                                                         (Slot.I s)) _ q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.b s) _
                                                         (fun i => (q2 i).b) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q6 :); have q12 := (Transfer.Prog.models_push _
                                                         (fun ρ => ℝ) (fixed ℝ) _ (Slot.a s) _ (fun i => (q2 i).a) q10 q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.b s / Slot.a s) _ (fun i =>
                                                         (q2 i).b / (q2 i).a) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q12) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1
                                                         (Slot.b s / Slot.a s)) _ q13 :); have q15 := (Transfer.tr_eq _ _ (Slot.ell s) (hlog (Slot.b s / Slot.a s)) _ _ q7 q14 :); have q17 := (Transfer.finish _ _ q15 (fun
                                                         (q16 : ShelfModel.Sample) => q0 (q2 q16)) :); (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q18 :)
                                                       exact Transfer.doneClose _ _ q20); clear s; intro s); rfl
  rw [e s, e t]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  refine log_close ?_ ?_ ?_ (b.mul (inv_close a (by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     have q3 := Tropic.Op.ltNot ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                                       (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (HB.a (Slot.I s))
                                                     have q4 := @Iff.mpr (0 < Slot.a s) (¬Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } true true (HB.a (Slot.I s))) q3
                                                       (@Iff.mp _ _ q3 (@HB.a_pos _))
                                                     exact Classical.byContradiction (fun (q1 : ¬0 < Slot.a s) => q1 q4))) (by 
                                                              (set_option backward.isDefEq.respectTransparency false in
                                                               rename_i qi1 _ _ _
                                                               let q2 := z.toSettings
                                                               let q3 := (Slot.a s)⁻¹
                                                               have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                               let q7 := Tropic.Step.one q6
                                                               have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (d z)) q2.bar q7) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                               have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                               have q10 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q2.G) (slotCap z)) (floorWide z))
                                                                 (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                               have q11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                                                               have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                                                               have q13 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                     Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5
                                                                                                     (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h =>
                                                                 Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 2 (Tropic.Step.cost q6 (slotCap z)) 9 rfl rfl
                                                               have q14 := Tropic.Mag.marked _ _ _ _ _ q13 (Tropic.Mag.rightMark _ _ _ _ q12)
                                                               have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 9 rfl rfl))) _ q14
                                                               have q16 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (slotCap z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                               let q17 := Tropic.Step.two q6
                                                               have q18 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                     Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5
                                                                                                     (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h =>
                                                                 Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 3 (slotCap z) 9 rfl rfl
                                                               have q19 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q2.G) (slotCap z)) (floorWide z))
                                                                 (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                               have q20 := Tropic.Mag.weak _ _ _ q17 _ _ q18 _ _ q13 (Tropic.Step.cost_lb q6 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q16) q19
                                                               have q22 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                     Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5
                                                                                                     (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h =>
                                                                 Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 13 (Tropic.Op.sub q6 q3 (slotCap z)) 9 rfl rfl
                                                               have q23 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 (slotCap z))) (Tropic.Op.leSub q6 q3 (slotCap z)) (And.left (@And.right _ _ qi1))
                                                               have q27 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (HB.a (Slot.I s))
                                                               have q29 := fun (q26 : Tropic.Good q6 true true q3) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q6 true true (HB.a (Slot.I s))) q27 (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                                 (@Tropic.Step.inv_good q6 _ q3 rfl _ _) q26)
                                                               have q31 := fun (q21 : ¬Tropic.Promo q6 true q3 (slotCap z)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                                                                 (@Tropic.Lin.ofNotPromo q6 _ q3 _ _ _ q18 q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 13))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q22 q23) :);
                                                                 have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 13 _ 9 rfl rfl) _ _ q18 q3 _
                                                                 (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ q24 :);
                                                                 (Tropic.Lin.finish q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6
                                                                                            (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6
                                                                                            (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8
                                                                    (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12
                                                                    (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) true q3 true (Tropic.Pack.spot (Nat.pow 9 1))
                                                                    (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 13)) (Tropic.Pack.spot (Nat.pow 9 3)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 9 13))))) q25 0 (@Tropic.checked q6 _ _ 9 rfl rfl) q29 :)
                                                               have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                                                               have q35 := fun (q33 : Tropic.Good q6 false false q3) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q6 true true (HB.a (Slot.I s))) q27 (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                                 (@Tropic.Step.inv_good q6 _ q3 rfl _ _) (@Tropic.Step.of_zero q6 q3 _ q33))
                                                               have q36 := Tropic.Mag.weak _ _ _ q17 _ _ (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) _ _ q18 q32 q35 q19
                                                               have q37 := Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q20 _ q36)
                                                               have q38 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                     Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5
                                                                                                     (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h =>
                                                                 Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 0 q7 9 rfl rfl
                                                               have q39 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                     Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5
                                                                                                     (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h =>
                                                                 Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 1 q3 9 rfl rfl
                                                               have q40 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                  Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h =>
                                                                                                  Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v
                                                                 (d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G)
                                                                 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                               have q42 := @Iff.mp _ (¬Tropic.Cmp q6 (slotCap z) (floorWide z) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                               have q43 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (floorWide z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                               have q44 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                     Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5
                                                                                                     (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h =>
                                                                 Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 4 (floorWide z) 9 rfl rfl
                                                               have q45 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                     Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5
                                                                                                     (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h =>
                                                                 Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 5 (Tropic.Step.cost q6 (floorWide z)) 9 rfl rfl
                                                               have q46 := Tropic.Mag.weak _ _ _ q17 _ _ q44 _ _ q45 (Tropic.Step.cost_lb q6 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q43) q19
                                                               have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _
                                                                 (Tropic.Mag.leftMark _ _ _ _ q11))) _ q46
                                                               have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q47
                                                               have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 4 _ 9 rfl rfl) q42 q9 _ q48 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                               have q50 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide z) (Scale.v (d z)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                               have q51 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (Scale.v (d z)) q7) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                               have q52 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                     Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5
                                                                                                     (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h =>
                                                                 Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 6 (Scale.v (d z)) 9 rfl rfl
                                                               have q53 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                     Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5
                                                                                                     (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h =>
                                                                 Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 7 (Tropic.Step.cost q6 (Scale.v (d z))) 9 rfl rfl
                                                               have q54 := Tropic.Mag.weak _ _ _ q17 _ _ q52 _ _ q53 (Tropic.Step.cost_lb q6 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q51) q19
                                                               have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 7 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q11)) _ q54
                                                               have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q55
                                                               have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 6 _ 9 rfl rfl) q50 q9 _ q56 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                               have q60 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                                                               have q61 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                     Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5
                                                                                                     (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h =>
                                                                 Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 9 (Scale.v q2.h) 9 rfl rfl
                                                               have q62 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                     Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5
                                                                                                     (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h =>
                                                                 Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 10 (Tropic.Step.cost q6 (Scale.v q2.h)) 9 rfl rfl
                                                               have q63 := Tropic.Mag.weak _ _ _ q17 _ _ q61 _ _ q62 (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q60) q19
                                                               have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 10 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q10)) _ q63
                                                               have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q64
                                                               have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 9 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))) q9 _ q65
                                                                 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                               have q67 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) (Scale.v q2.G) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                                                               have q68 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                     Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5
                                                                                                     (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h =>
                                                                 Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 11 (Scale.v q2.G) 9 rfl rfl
                                                               have q69 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                     Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5
                                                                                                     (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6
                                                                 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h =>
                                                                 Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 12 (Tropic.Step.cost q6 (Scale.v q2.G)) 9 rfl rfl
                                                               have q70 := Tropic.Mag.weak _ _ _ q17 _ _ q68 _ _ q69 (Tropic.Step.cost_lb q6 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q67) q19
                                                               have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 12 _ 9 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ _ q12)) _ q70
                                                               have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q71
                                                               have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 11 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))) q9 _ q72
                                                                 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                               have q75 := fun (q1 : ¬Scale.Mod q2.G q3) => have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q39 q1 q9 _ q37 q40 :); have q58 := (Tropic.Mag.joinOut _ _ _ _
                                                                 (Tropic.Mag.joinOut _ _ _ _ q41 q49) q57 :); have q59 := (Tropic.Mag.joinOut _ _ _ _ q58 (@Tropic.Mag.forceOut q6 _ _ _ q7 _ q38 _ _
                                                                 (@Tropic.spot_intro q6 _ 8 _ 9 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q6 _ _ _ _ _ (@Tropic.spot_intro q6 _ 8 _ 9 rfl rfl) q7 _ q38 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                 (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10))) (@Tropic.checked q6 _ _ 9 rfl rfl)) :); have q74 := (Tropic.Mag.joinOut _ _ _ _
                                                                 (Tropic.Mag.joinOut _ _ _ _ q59 q66) q73 :); (Tropic.Mag.finish _ _ q74 :)
                                                               exact Classical.byContradiction q75))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                           rename_i qi1 _ _ _
                                                                                                           let q2 := z.toSettings
                                                                                                           let q3 := Scale.v q2.G
                                                                                                           have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                           let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                                           let q7 := Tropic.Step.one q6
                                                                                                           have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (d z)) q2.bar q7) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                                                                           have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                                                           have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                           let q12 := Tropic.Op.sub q6 (HB.b (Slot.I t)) (2 * Slot.a t)
                                                                                                           have q13 := Tropic.Op.subRow q6 (HB.b (Slot.I s)) (slotCap z)
                                                                                                           let q14 := Tropic.Op.sub q6 (HB.b (Slot.I t)) (HB.a (Slot.I t))
                                                                                                           let q15 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h =>
                                                                                                                                              q7) fun h => HB.b (Slot.I s)) (Tropic.fork q6 2 (fun h => Slot.b s - Slot.b t) (Tropic.fork q6 3
                                                                                                                                              (fun h => q12) fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) (slotCap z)))) (Tropic.fork q6 6
                                                                                                                                              (Tropic.fork q6 5 (fun h => slotCap z) fun h => HB.b (Slot.I t)) (Tropic.fork q6 7 (fun h => q14)
                                                                                                                                              (Tropic.fork q6 8 (fun h => HB.a (Slot.I t)) fun h => 2 * Slot.a t)))) (Tropic.fork q6 14
                                                                                                             (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z) (Tropic.fork q6 12 (fun h =>
                                                                                                             Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 13 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))))
                                                                                                             (Tropic.fork q6 16 (Tropic.fork q6 15 (fun h => q2.bar) fun h => Scale.v q2.h) (Tropic.fork q6 17 (fun h => Tropic.Step.cost q6
                                                                                                             (Scale.v q2.h)) (Tropic.fork q6 18 (fun h => q3) fun h => Tropic.Step.cost q6 q3)))) }
                                                                                                           have q16 := Tropic.spot_intro q6 q15 4 (Tropic.Op.sub q6 (HB.b (Slot.I s)) (slotCap z)) 25 rfl rfl
                                                                                                           have q17 := Tropic.spot_intro q6 q15 5 (slotCap z) 25 rfl rfl
                                                                                                           have q18 := Tropic.spot_intro q6 q15 1 (HB.b (Slot.I s)) 25 rfl rfl
                                                                                                           have q19 := Tropic.spot_intro q6 q15 2 (Slot.b s - Slot.b t) 25 rfl rfl
                                                                                                           have q20 := Tropic.spot_intro q6 q15 6 (HB.b (Slot.I t)) 25 rfl rfl
                                                                                                           have q21 := Tropic.Op.subRow q6 (HB.b (Slot.I s)) (HB.b (Slot.I t))
                                                                                                           have q22 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q18 q21)
                                                                                                           have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q13) _ q22
                                                                                                           have q24 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q14 _
                                                                                                             (@Tropic.spot_intro q6 q15 7 q14 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 8 _ 25 rfl rfl) _ _ q20 (@Tropic.Op.subRow q6 _ _))) 2
                                                                                                           have q25 := Tropic.spot_intro q6 q15 9 (2 * Slot.a t) 25 rfl rfl
                                                                                                           have q26 := Tropic.spot_intro q6 q15 8 (HB.a (Slot.I t)) 25 rfl rfl
                                                                                                           have q27 := Tropic.Op.scaleMul q6 2 (HB.a (Slot.I t)) (2 * Slot.a t) 1 2 rfl (Tropic.Op.castRow q6 2)
                                                                                                           have q28 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q25 _ _ q26 _ _ q27)
                                                                                                           have q29 := Tropic.Op.subRow q6 (HB.b (Slot.I t)) (2 * Slot.a t)
                                                                                                           have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 3 q12 25 rfl rfl) _ _ q25 _ _ q20 q29
                                                                                                           have q31 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q30)
                                                                                                           have q32 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q31)
                                                                                                           have q34 := Tropic.spot_intro q6 q15 10 (Tropic.Step.cost q6 (slotCap z)) 25 rfl rfl
                                                                                                           have q35 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6
                                                                                                             (Tropic.Mag.join q6 q3 (slotCap z)) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                                                                           have q36 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q35)
                                                                                                           have q37 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q36)
                                                                                                           have q38 := Tropic.Mag.marked _ _ _ _ _ q34 (Tropic.Mag.rightMark _ _ _ _ q37)
                                                                                                           have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q15 _ _ (@Tropic.Mag.ofOne q6 q15 _
                                                                                                             (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl))) _ q38
                                                                                                           have q40 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (slotCap z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                                                           let q41 := Tropic.Step.two q6
                                                                                                           have q42 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6
                                                                                                             (Tropic.Mag.join q6 q3 (slotCap z)) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                                                                           have q43 := Tropic.Mag.weak _ _ _ q41 _ _ q17 _ _ q34 (Tropic.Step.cost_lb q6 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q40) q42
                                                                                                           have q56 := Tropic.Op.ltNot q6 (HB.a (Slot.I t)) (HB.b (Slot.I t))
                                                                                                           have q57 := Tropic.Op.leSub q6 (HB.b (Slot.I t)) (HB.a (Slot.I t))
                                                                                                           have q59 := fun (q55 : Tropic.Good q6 false false q14) => have q58 := (@Iff.mpr _ (Tropic.Good q6 true true q14) q57
                                                                                                             (Tropic.Step.of_zero _ _ true q55) :); (Iff.mp q56 (HB.lt (Slot.I t)) q58 :)
                                                                                                           have q64 := Tropic.spot_intro q6 q15 11 (floorWide z) 25 rfl rfl
                                                                                                           have q65 := @Iff.mp _ (¬Tropic.Cmp q6 (slotCap z) (floorWide z) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                                                           have q66 := Tropic.spot_intro q6 q15 12 (Tropic.Step.cost q6 (floorWide z)) 25 rfl rfl
                                                                                                           have q67 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (floorWide z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                                                                                             (@gaps_floorWide z)))
                                                                                                           have q68 := Tropic.Mag.weak _ _ _ q41 _ _ q64 _ _ q66 (Tropic.Step.cost_lb q6 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q67) q42
                                                                                                           have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q15 _ _ _ (@Tropic.spot_intro q6 q15 12 _ 25 rfl rfl)
                                                                                                             (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q36))) _ q68
                                                                                                           have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q15 _ _ (@Tropic.Mag.ofOne q6 q15 _
                                                                                                             (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl))) _ q69
                                                                                                           have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl) _ _ q64 q65 q9 _ q70
                                                                                                             (@Tropic.checked q6 q15 _ 25 rfl rfl)
                                                                                                           have q72 := Tropic.spot_intro q6 q15 13 (Scale.v (d z)) 25 rfl rfl
                                                                                                           have q73 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide z) (Scale.v (d z)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _
                                                                                                             (@gaps_floorWide z)))
                                                                                                           have q74 := Tropic.spot_intro q6 q15 14 (Tropic.Step.cost q6 (Scale.v (d z))) 25 rfl rfl
                                                                                                           have q75 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (Scale.v (d z)) q7) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                                                                           have q76 := Tropic.Mag.weak _ _ _ q41 _ _ q72 _ _ q74 (Tropic.Step.cost_lb q6 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q75) q42
                                                                                                           have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q15 _ _ _ (@Tropic.spot_intro q6 q15 14 _ 25 rfl rfl)
                                                                                                             (@Tropic.Mag.rightMark q6 _ _ _ q36)) _ q76
                                                                                                           have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q15 _ _ (@Tropic.Mag.ofOne q6 q15 _
                                                                                                             (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl))) _ q77
                                                                                                           have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl) _ _ q72 q73 q9 _ q78
                                                                                                             (@Tropic.checked q6 q15 _ 25 rfl rfl)
                                                                                                           have q82 := Tropic.spot_intro q6 q15 16 (Scale.v q2.h) 25 rfl rfl
                                                                                                           have q83 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                                                                                                           have q84 := Tropic.Mag.weak _ _ _ q41 _ _ q82 _ _ (@Tropic.spot_intro q6 q15 17 _ 25 rfl rfl) (Tropic.Step.cost_lb q6 (Scale.v q2.h))
                                                                                                             (Tropic.Step.cmp_z _ _ _ _ q83) q42
                                                                                                           have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q15 _ _ _ (@Tropic.spot_intro q6 q15 17 _ 25 rfl rfl)
                                                                                                             (@Tropic.Mag.rightMark q6 _ _ _ q35)) _ q84
                                                                                                           have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q15 _ _ (@Tropic.Mag.ofOne q6 q15 _
                                                                                                             (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl))) _ q85
                                                                                                           have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl) _ _ q82 (@Iff.mp _ _ (@Iff.refl _)
                                                                                                             (@And.left _ _ (@And.right _ _ q4))) q9 _ q86 (@Tropic.checked q6 q15 _ 25 rfl rfl)
                                                                                                           have q88 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q3 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                                                                                                           have q89 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q6 q15 18 q3 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 19 _ 25 rfl rfl)
                                                                                                             (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q88) q42
                                                                                                           have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q15 _ q3 _ (@Tropic.spot_intro q6 q15 19 _ 25 rfl rfl)
                                                                                                             (@Tropic.Mag.leftMark q6 _ q3 _ q37)) _ q89
                                                                                                           have q91 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q15 _ _ (@Tropic.Mag.ofOne q6 q15 _
                                                                                                             (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl))) _ q90
                                                                                                           have q92 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl) _ _
                                                                                                             (Tropic.spot_intro q6 q15 18 q3 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))) q9 _ q91
                                                                                                             (@Tropic.checked q6 q15 _ 25 rfl rfl)
                                                                                                           have q96 := Tropic.Op.leSub q6 (HB.b (Slot.I t)) (2 * Slot.a t)
                                                                                                           have q97 := @Iff.mp _ (Tropic.Good q6 true true q12) q96 (b_le t)
                                                                                                           have q98 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q15 3 q12 25 rfl rfl) q97
                                                                                                           have q100 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (HB.b (Slot.I s)) (slotCap z))) (Tropic.Op.leSub q6 (HB.b
                                                                                                             (Slot.I s)) (slotCap z)) (@And.left _ _ qi1)
                                                                                                           have q104 := fun (q102 : Tropic.Good q6 true true q14) => Iff.mp q56 (HB.lt (Slot.I t)) (@Iff.mpr _ _ q57 q102)
                                                                                                           have q129 := fun (q127 : ¬Tropic.Good q6 true false q14) => Iff.mp q56 (HB.lt (Slot.I t)) (@Iff.mpr _ _ q57
                                                                                                             (@Tropic.Step.sign_cover q6 q14 q127))
                                                                                                           have q130 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q15 7 q14 25 rfl rfl) (Classical.byContradiction q129)
                                                                                                           have q131 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 7)) q130 2
                                                                                                           have q141 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q7 (Slot.b s - Slot.b t)) (@Iff.refl _) b
                                                                                                           have q144 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 25 3))))))) 25 rfl rfl
                                                                                                           have q146 := fun (q1 : ¬Grow q3 (Slot.b s) 1) => have q50 := (fun (q45 : Tropic.Cmp q6 q41 (HB.b (Slot.I s))
                                                                                                             (Slot.b s - Slot.b t)) => have q46 := (Tropic.Step.cmp_link _ _ _ _ q45 (Tropic.Step.cmp_z q6 q3 (HB.b (Slot.I s)) q7 q1) :);
                                                                                                             have q47 := (Tropic.Mag.strong _ _ q3 _ _ _ q19 _ _ (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl) (@Iff.mp _ _
                                                                                                             (@Iff.refl _) b) q46 :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ q19 q45 (Tropic.Step.cmp_z q6 q3 (HB.b (Slot.I s)) q7 q1)
                                                                                                             (Tropic.Mag.twoMark q6 q3) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                             (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl) _ _ q18 q1 q9 _ (Tropic.Mag.plus _ _ _ _ q47 _ q48)
                                                                                                             (@Tropic.checked q6 q15 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :) :); have q51 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                             (@Tropic.Lin.ofZero q6 q15 _ _ _ (@Tropic.Lin.rzPlus q6 q15 _ (@Tropic.Lin.rzPlus q6 q15 _ q22 _ q24) _
                                                                                                             (Tropic.Lin.rzPlus _ _ _ q28 _ q30))) (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q19 q50) :);
                                                                                                             have q111 := (fun (q52 : Tropic.Cmp q6 q41 (HB.b (Slot.I s)) q14) => have q94 := (fun (q54 : Tropic.Promo q6 true q14
                                                                                                             (slotCap z)) => have q60 := (Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q6 q15 7 q14 25 rfl rfl) _ _ q17
                                                                                                             (Tropic.Step.promo_cmp _ _ _ _ q54) q59 q42 :); have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q15 _ q41 _ _ q18 q14 _
                                                                                                             (Tropic.spot_intro q6 q15 7 q14 25 rfl rfl) q52 (Tropic.Step.cmp_z q6 q3 (HB.b (Slot.I s)) q7 q1) q42) _ q60 :);
                                                                                                             have q62 := (Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q43 _ q61) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                             (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl) _ _ q18 q1 q9 _ q62 (@Tropic.checked q6 q15 _ 25 rfl rfl) :);
                                                                                                             have q80 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q63 q71) q79 :); have q81 := (Tropic.Mag.joinOut _ _ _ _ q80
                                                                                                             (@Tropic.Mag.forceOut q6 q15 _ _ q7 _ (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl) _ _
                                                                                                             (@Tropic.spot_intro q6 q15 15 _ 25 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q6 q15 _ _ _ _
                                                                                                             (@Tropic.spot_intro q6 q15 15 _ 25 rfl rfl) q7 _ (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl) (And.left q4)
                                                                                                             (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q35)))
                                                                                                             (@Tropic.checked q6 q15 _ 25 rfl rfl)) :); have q93 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q81 q87) q92 :);
                                                                                                             (Tropic.Mag.finish _ _ q93 :) :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q15 _ q14 _
                                                                                                             (Tropic.Lin.rzPlus _ _ _ q23 _ q31)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))
                                                                                                             (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q94) :); have q106 := (fun (q53 : ¬Tropic.Promo q6 false q14 (Slot.b s - Slot.b t)) =>
                                                                                                             have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q53)
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q98 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q16 q100) _ q99 :); (Tropic.Lin.finish q6 q15 true q14 true
                                                                                                             (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.spot_intro q6 q15 7 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5)))
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                             (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))) (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot
                                                                                                             (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                             (Nat.pow 25 8)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 9)))
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 25 3)))))) (Tropic.Lin.plus _ _ _ _ _ q95 _ q101) 1 (@Tropic.checked q6 q15 _ 25 rfl rfl) q104 :) :);
                                                                                                             have q107 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q106) :);
                                                                                                             have q108 := (Tropic.Mag.strong _ _ q3 _ _ _ q19 _ _ (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) b)
                                                                                                             (Tropic.Step.cmp_link _ q41 _ _ q107 q59) :); have q109 := (Tropic.Mag.plus _ _ _ _ q108 _ (@Tropic.Mag.plus q6 q15 q3 _
                                                                                                             (@Tropic.Mag.weak q6 q15 q3 q41 _ _ q18 q14 _ (Tropic.spot_intro q6 q15 7 q14 25 rfl rfl) q52 (Tropic.Step.cmp_z q6 q3 (HB.b
                                                                                                             (Slot.I s)) q7 q1) (Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q15 q3 q41 q14 _
                                                                                                             (Tropic.spot_intro q6 q15 7 q14 25 rfl rfl) _ _ q19 q107 q59 (Tropic.Mag.twoMark q6 q3))) :);
                                                                                                             have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl) _ _ q18 q1 q9 _ q109
                                                                                                             (@Tropic.checked q6 q15 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q110 :) :); have q112 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                                             (Tropic.spot_intro q6 q15 7 q14 25 rfl rfl) q111 :); have q113 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                                                                                             (Nat.pow 25 7)) q112 2 :); have q117 := (fun (q44 : ¬Tropic.Cmp q6 q41 (HB.b (Slot.I s)) q12) =>
                                                                                                             have q114 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q15 3 q12 25 rfl rfl) q44 :);
                                                                                                             have q115 := (Tropic.Lin.plus _ _ _ _ _ q113 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q114 :);
                                                                                                             (Tropic.Lin.finish q6 q15 false (HB.b (Slot.I s)) false (Tropic.Pack.spot (Nat.pow 25 1)) q18 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
                                                                                                             (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 25 6))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                             (Nat.pow 25 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 8)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))
                                                                                                             (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 7)) 2) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q115) 0 (@Tropic.checked q6 q15 _ 25 rfl rfl)
                                                                                                             (Tropic.Step.cmp_z q6 q3 (HB.b (Slot.I s)) q7 q1) :) :); have q118 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _
                                                                                                             (Tropic.spot_intro q6 q15 3 q12 25 rfl rfl) (Classical.byContradiction q117) (Tropic.Step.cmp_z q6 q3 (HB.b
                                                                                                             (Slot.I s)) q7 q1) q42 :); have q125 := (fun (q33 : Tropic.Promo q6 true q12 (slotCap z)) =>
                                                                                                             have q119 := (Tropic.Mag.plus _ _ _ _ q118 _ (@Tropic.Mag.weak q6 q15 _ q41 q12 _
                                                                                                             (Tropic.spot_intro q6 q15 3 q12 25 rfl rfl) _ _ q17 (@Tropic.Step.promo_cmp q6 q12 _ _ q33) (@Tropic.Step.cmp_link q6 q41 _ q12
                                                                                                             (Classical.byContradiction q117) (Tropic.Step.cmp_z q6 q3 (HB.b (Slot.I s)) q7 q1)) q42) :);
                                                                                                             have q120 := (Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q43 _ q119) :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                             (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl) _ _ q18 q1 q9 _ q120 (@Tropic.checked q6 q15 _ 25 rfl rfl) :);
                                                                                                             have q122 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q121 q71) q79 :);
                                                                                                             have q123 := (Tropic.Mag.joinOut _ _ _ _ q122 (@Tropic.Mag.forceOut q6 q15 _ _ q7 _ (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl) _ _
                                                                                                             (@Tropic.spot_intro q6 q15 15 _ 25 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q6 q15 _ _ _ _
                                                                                                             (@Tropic.spot_intro q6 q15 15 _ 25 rfl rfl) q7 _ (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl) (And.left q4)
                                                                                                             (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q35)))
                                                                                                             (@Tropic.checked q6 q15 _ 25 rfl rfl)) :); have q124 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q123 q87) q92 :);
                                                                                                             (Tropic.Mag.finish _ _ q124 :) :); have q126 := (Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))
                                                                                                             (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q125) :); have q136 := (fun (q134 : Tropic.Good q6 true false q12) =>
                                                                                                             Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q117) (Tropic.Step.cmp_z q6 q3 (HB.b (Slot.I s)) q7 q1)
                                                                                                             (Tropic.Step.sign_zero _ _ q134 q97) :); have q138 := (fun (q10 : ¬Tropic.Promo q6 false q12 (Slot.b s - Slot.b t)) =>
                                                                                                             have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q10) _ q131 :);
                                                                                                             have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))
                                                                                                             (@Tropic.Lin.ofGood q6 q15 _ q12 _ _ _ q16 q100) _ q132 :); (Tropic.Lin.finish q6 q15 true q12 false (Tropic.Pack.spot
                                                                                                             (Nat.pow 25 3)) (@Tropic.spot_intro q6 _ 3 q12 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
                                                                                                             (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8)))
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                             (Tropic.Pack.spot (Nat.pow 25 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 8)) 2)))) (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 25 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 7)) 2))))
                                                                                                             (Tropic.Lin.plus _ _ _ _ _ q126 _ q133) 0 (@Tropic.checked q6 q15 _ 25 rfl rfl) q136 :) :);
                                                                                                             have q139 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q138) :); have q140 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                             (Classical.byContradiction q117) (Tropic.Step.cmp_z q6 q3 (HB.b (Slot.I s)) q7 q1) :);
                                                                                                             have q142 := (Tropic.Mag.strong _ _ q3 _ _ _ q19 _ _ (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl) q141
                                                                                                             (Tropic.Step.cmp_link _ q41 _ _ q139 q140) :); have q143 := (Tropic.Mag.plus _ _ _ _ q142 _ (@Tropic.Mag.plus q6 q15 q3 _
                                                                                                             (@Tropic.Mag.weak q6 q15 q3 q41 _ _ q18 q12 _ (Tropic.spot_intro q6 q15 3 q12 25 rfl rfl) (Classical.byContradiction q117)
                                                                                                             (Tropic.Step.cmp_z q6 q3 (HB.b (Slot.I s)) q7 q1) (Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q15 q3 q41 q12 _
                                                                                                             (Tropic.spot_intro q6 q15 3 q12 25 rfl rfl) _ _ q19 q139 q140 (Tropic.Mag.twoMark q6 q3))) :);
                                                                                                             have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 25 rfl rfl) _ _ q18 q1 q9 _ q143 q144 :);
                                                                                                             (Tropic.Mag.finish _ _ q145 :)
                                                                                                           exact Classical.byContradiction q146)) (by 
                                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                                    rename_i qi1 _ _ _
                                                                                    let q2 := z.toSettings
                                                                                    let q3 := (Slot.a s)⁻¹
                                                                                    have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                    let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                    let q7 := Tropic.Step.one q6
                                                                                    have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (d z)) q2.bar q7) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                                                    have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                                    have q10 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q2.G)
                                                                                      (slotCap z)) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                                                    have q11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                                                                                    have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                                                                                    have q13 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3)
                                                                                                                          fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h =>
                                                                                                                          floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z))))
                                                                                                                          (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar)
                                                                                      fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12
                                                                                      (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 2 (Tropic.Step.cost q6 (slotCap z)) 9 rfl rfl
                                                                                    have q14 := Tropic.Mag.marked _ _ _ _ _ q13 (Tropic.Mag.rightMark _ _ _ _ q12)
                                                                                    have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 9 rfl rfl))) _ q14
                                                                                    have q16 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (slotCap z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                                    let q17 := Tropic.Step.two q6
                                                                                    have q18 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3)
                                                                                                                          fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h =>
                                                                                                                          floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z))))
                                                                                                                          (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar)
                                                                                      fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12
                                                                                      (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 3 (slotCap z) 9 rfl rfl
                                                                                    have q19 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q2.G)
                                                                                      (slotCap z)) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                                                    have q20 := Tropic.Mag.weak _ _ _ q17 _ _ q18 _ _ q13 (Tropic.Step.cost_lb q6 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q16) q19
                                                                                    have q22 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3)
                                                                                                                          fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h =>
                                                                                                                          floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z))))
                                                                                                                          (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar)
                                                                                      fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12
                                                                                      (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 13 (Tropic.Op.sub q6 q3 (slotCap z)) 9 rfl rfl
                                                                                    have q23 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 (slotCap z))) (Tropic.Op.leSub q6 q3 (slotCap z)) (And.left (@And.right _ _ qi1))
                                                                                    have q27 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (HB.a (Slot.I s))
                                                                                    have q29 := fun (q26 : Tropic.Good q6 true true q3) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q6 true true (HB.a (Slot.I s))) q27 (HB.a_pos (Slot.I s))
                                                                                      (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q3 rfl _ _) q26)
                                                                                    have q31 := fun (q21 : ¬Tropic.Promo q6 true q3 (slotCap z)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                                                                                      (@Tropic.Lin.ofNotPromo q6 _ q3 _ _ _ q18 q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 13))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q22 q23) :);
                                                                                      have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 13 _ 9 rfl rfl) _ _ q18 q3 _
                                                                                      (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ q24 :);
                                                                                      (Tropic.Lin.finish q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                                                                                                 Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z)
                                                                                                                 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7
                                                                                         (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10
                                                                                         (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h =>
                                                                                         Tropic.Op.sub q6 q3 (slotCap z)))) }) true q3 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) (Tropic.Pack.plus
                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 13)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                         (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 13))))) q25 0
                                                                                         (@Tropic.checked q6 _ _ 9 rfl rfl) q29 :)
                                                                                    have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                                                                                    have q35 := fun (q33 : Tropic.Good q6 false false q3) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q6 true true (HB.a (Slot.I s))) q27 (HB.a_pos
                                                                                      (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q3 rfl _ _) (@Tropic.Step.of_zero q6 q3 _ q33))
                                                                                    have q36 := Tropic.Mag.weak _ _ _ q17 _ _ (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) _ _ q18 q32 q35 q19
                                                                                    have q37 := Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q20 _ q36)
                                                                                    have q38 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3)
                                                                                                                          fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h =>
                                                                                                                          floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z))))
                                                                                                                          (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar)
                                                                                      fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12
                                                                                      (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 0 q7 9 rfl rfl
                                                                                    have q39 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3)
                                                                                                                          fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h =>
                                                                                                                          floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z))))
                                                                                                                          (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar)
                                                                                      fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12
                                                                                      (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 1 q3 9 rfl rfl
                                                                                    have q40 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3)
                                                                                                                       fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z)
                                                                                                                       (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 9
                                                                                      (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 11
                                                                                      (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G))
                                                                                      fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                      (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))
                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                                                                                      (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                                                    have q42 := @Iff.mp _ (¬Tropic.Cmp q6 (slotCap z) (floorWide z) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                                    have q43 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (floorWide z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                                    have q44 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3)
                                                                                                                          fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h =>
                                                                                                                          floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z))))
                                                                                                                          (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar)
                                                                                      fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12
                                                                                      (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 4 (floorWide z) 9 rfl rfl
                                                                                    have q45 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3)
                                                                                                                          fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h =>
                                                                                                                          floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z))))
                                                                                                                          (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar)
                                                                                      fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12
                                                                                      (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 5 (Tropic.Step.cost q6 (floorWide z)) 9 rfl rfl
                                                                                    have q46 := Tropic.Mag.weak _ _ _ q17 _ _ q44 _ _ q45 (Tropic.Step.cost_lb q6 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q43) q19
                                                                                    have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _
                                                                                      (Tropic.Mag.leftMark _ _ _ _ q11))) _ q46
                                                                                    have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q47
                                                                                    have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 4 _ 9 rfl rfl) q42 q9 _ q48 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                                                    have q50 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide z) (Scale.v (d z)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                                    have q51 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (Scale.v (d z)) q7) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                                                    have q52 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3)
                                                                                                                          fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h =>
                                                                                                                          floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z))))
                                                                                                                          (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar)
                                                                                      fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12
                                                                                      (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 6 (Scale.v (d z)) 9 rfl rfl
                                                                                    have q53 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3)
                                                                                                                          fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h =>
                                                                                                                          floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z))))
                                                                                                                          (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar)
                                                                                      fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12
                                                                                      (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 7 (Tropic.Step.cost q6 (Scale.v (d z))) 9 rfl rfl
                                                                                    have q54 := Tropic.Mag.weak _ _ _ q17 _ _ q52 _ _ q53 (Tropic.Step.cost_lb q6 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q51) q19
                                                                                    have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 7 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q11)) _ q54
                                                                                    have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q55
                                                                                    have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 6 _ 9 rfl rfl) q50 q9 _ q56 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                                                    have q60 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                                                                                    have q61 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3)
                                                                                                                          fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h =>
                                                                                                                          floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z))))
                                                                                                                          (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar)
                                                                                      fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12
                                                                                      (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 9 (Scale.v q2.h) 9 rfl rfl
                                                                                    have q62 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3)
                                                                                                                          fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h =>
                                                                                                                          floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z))))
                                                                                                                          (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar)
                                                                                      fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12
                                                                                      (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 10 (Tropic.Step.cost q6 (Scale.v q2.h)) 9 rfl rfl
                                                                                    have q63 := Tropic.Mag.weak _ _ _ q17 _ _ q61 _ _ q62 (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q60) q19
                                                                                    have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 10 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q10)) _ q63
                                                                                    have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q64
                                                                                    have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 9 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                                      (@And.right _ _ q4))) q9 _ q65 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                                                    have q67 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) (Scale.v q2.G) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                                                                                    have q68 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3)
                                                                                                                          fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h =>
                                                                                                                          floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z))))
                                                                                                                          (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar)
                                                                                      fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12
                                                                                      (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 11 (Scale.v q2.G) 9 rfl rfl
                                                                                    have q69 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3)
                                                                                                                          fun h => Tropic.Step.cost q6 (slotCap z))) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h =>
                                                                                                                          floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z))))
                                                                                                                          (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) (Tropic.fork q6 8 (fun h => q2.bar)
                                                                                      fun h => Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12
                                                                                      (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h => Tropic.Op.sub q6 q3 (slotCap z)))) }) 12 (Tropic.Step.cost q6 (Scale.v q2.G)) 9 rfl rfl
                                                                                    have q70 := Tropic.Mag.weak _ _ _ q17 _ _ q68 _ _ q69 (Tropic.Step.cost_lb q6 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q67) q19
                                                                                    have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 12 _ 9 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ _ q12)) _ q70
                                                                                    have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q71
                                                                                    have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 11 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                                      (@And.right _ _ q4))) q9 _ q72 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                                                    have q75 := fun (q1 : ¬Grow (Scale.v q2.G) q3 1) => have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q39 q1 q9 _ q37 q40 :);
                                                                                      have q58 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q49) q57 :); have q59 := (Tropic.Mag.joinOut _ _ _ _ q58
                                                                                      (@Tropic.Mag.forceOut q6 _ _ _ q7 _ q38 _ _ (@Tropic.spot_intro q6 _ 8 _ 9 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q6 _ _ _ _ _
                                                                                      (@Tropic.spot_intro q6 _ 8 _ 9 rfl rfl) q7 _ q38 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 _ _ _
                                                                                      (Tropic.Mag.leftMark _ _ _ _ q10))) (@Tropic.checked q6 _ _ 9 rfl rfl)) :); have q74 := (Tropic.Mag.joinOut _ _ _ _
                                                                                      (Tropic.Mag.joinOut _ _ _ _ q59 q66) q73 :); (Tropic.Mag.finish _ _ q74 :)
                                                                                    exact Classical.byContradiction q75))) <;> (first
                                                                                                                                | (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                   rename_i qi1 _ _ _
                                                                                                                                   let q2 := (Slot.a s)⁻¹
                                                                                                                                   let q3 := Slot.b s * q2
                                                                                                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                                   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                                                                   let q7 := Tropic.Op.sub q6 (HB.b (Slot.I t)) (HB.a (Slot.I t))
                                                                                                                                   let q8 := Slot.b s - Slot.b t
                                                                                                                                   have q9 := Tropic.Op.subRow q6 (HB.b (Slot.I t)) (HB.a (Slot.I t))
                                                                                                                                   let q10 := Tropic.Step.one q6
                                                                                                                                   let q11 := HB.a (Slot.I s)
                                                                                                                                   let q12 := HB.b (Slot.I s)
                                                                                                                                   let q13 := Tropic.Op.sub q6 q12 q11
                                                                                                                                   let q14 := z.toSettings
                                                                                                                                   have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                                   let q16 := Tropic.Op.sub q6 q12 (2 * Slot.a s)
                                                                                                                                   let q17 : (Tropic.Basis q6) := { base := 27, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q10) fun h => q11)) (Tropic.fork q6 3 (fun h => q2) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => slotCap z))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q13) (Tropic.fork q6 7 (fun h => q7) fun h => floorWide z)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (d z)) (Tropic.fork q6 11 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) fun h => q14.bar)))) (Tropic.fork q6 18
                                                                                                                                     (Tropic.fork q6 15 (Tropic.fork q6 13 (fun h => Scale.v q14.h) (Tropic.fork q6 14 (fun h =>
                                                                                                                                     Tropic.Step.cost q6 (Scale.v q14.h)) fun h => Scale.v q14.G)) (Tropic.fork q6 16 (fun h =>
                                                                                                                                     Tropic.Step.cost q6 (Scale.v q14.G)) (Tropic.fork q6 17 (fun h => HB.b (Slot.I t)) fun h => q12)))
                                                                                                                                     (Tropic.fork q6 21 (Tropic.fork q6 19 (fun h => HB.a (Slot.I t)) (Tropic.fork q6 20 (fun h => 2 * Slot.a t)
                                                                                                                                     fun h => Tropic.Op.sub q6 (HB.b (Slot.I t)) (2 * Slot.a t))) (Tropic.fork q6 23 (Tropic.fork q6 22
                                                                                                                                     (fun h => 2 * Slot.a s) fun h => q16) (Tropic.fork q6 24 (fun h => Tropic.Op.sub q6 q2 (slotCap z))
                                                                                                                                     fun h => Slot.a s - Slot.a t)))) }
                                                                                                                                   have q18 := Tropic.spot_intro q6 q17 19 (HB.a (Slot.I t)) 27 rfl rfl
                                                                                                                                   have q19 := Tropic.spot_intro q6 q17 17 (HB.b (Slot.I t)) 27 rfl rfl
                                                                                                                                   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 7 q7 27 rfl rfl) _ _ q18 _ _ q19 q9
                                                                                                                                   have q21 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) 2
                                                                                                                                   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q8 _
                                                                                                                                     (@Tropic.spot_intro q6 _ 0 q8 27 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 17 _ 27 rfl rfl) _ _
                                                                                                                                     (@Tropic.spot_intro q6 _ 18 _ 27 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q21
                                                                                                                                   have q23 := Tropic.spot_intro q6 q17 20 (2 * Slot.a t) 27 rfl rfl
                                                                                                                                   have q24 := Tropic.Op.scaleMul q6 2 (HB.a (Slot.I t)) (2 * Slot.a t) 1 2 rfl (Tropic.Op.castRow q6 2)
                                                                                                                                   have q25 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q23 _ _ q18 _ _ q24)
                                                                                                                                   have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.radd q6 q17 _ _
                                                                                                                                     (@Tropic.spot_intro q6 q17 21 _ 27 rfl rfl) _ _ q23 _ _ q19 (@Tropic.Op.subRow q6 _ _))
                                                                                                                                   have q27 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q26)
                                                                                                                                   have q31 := Tropic.Op.ltNot q6 (HB.a (Slot.I t)) (HB.b (Slot.I t))
                                                                                                                                   have q32 := Tropic.Op.leSub q6 (HB.b (Slot.I t)) (HB.a (Slot.I t))
                                                                                                                                   have q34 := fun (q30 : Tropic.Good q6 false false q7) => have q33 := (@Iff.mpr _
                                                                                                                                     (Tropic.Good q6 true true q7) q32 (Tropic.Step.of_zero _ _ true q30) :);
                                                                                                                                     (Iff.mp q31 (HB.lt (Slot.I t)) q33 :)
                                                                                                                                   let q35 := Tropic.Step.two q6
                                                                                                                                   have q39 := fun (q37 : Tropic.Good q6 false false q2) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11)
                                                                                                                                     (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                                                                                                     (@Tropic.Step.inv_good q6 q11 q2 rfl _ _) (@Tropic.Step.of_zero q6 q2 _ q37))
                                                                                                                                   have q42 := fun (q40 : ¬Tropic.Good q6 true false q2) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11)
                                                                                                                                     (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                                                                                                     (@Tropic.Step.inv_good q6 q11 q2 rfl _ _) (@Tropic.Step.sign_cover q6 q2 q40))
                                                                                                                                   have q53 := Tropic.spot_intro q6 q17 21 (Tropic.Op.sub q6 (HB.b (Slot.I t)) (2 * Slot.a t)) 27 rfl rfl
                                                                                                                                   have q54 := Tropic.Op.leSub q6 (HB.b (Slot.I t)) (2 * Slot.a t)
                                                                                                                                   have q55 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (HB.b (Slot.I t)) (2 * Slot.a t))) q54
                                                                                                                                     (b_le t)
                                                                                                                                   have q59 := fun (q57 : Tropic.Good q6 true true q7) => Iff.mp q31 (HB.lt (Slot.I t)) (@Iff.mpr _ _ q32 q57)
                                                                                                                                   have q63 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 1 q10 27 rfl rfl)
                                                                                                                                   let q64 := Scale.v q14.r
                                                                                                                                   let q65 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6
                                                                                                                                     (Scale.v q14.G) (slotCap z)) (floorWide z)) (Scale.v (d z))) q64) (Scale.v q14.h)
                                                                                                                                   have q66 := Tropic.Mag.ofUnit _ _ q65 _ (Tropic.Mag.negUnit _ _ _ q63)
                                                                                                                                   have q71 := fun (q67 : Tropic.Good q6 false false q11) => have q68 := (Iff.mpr
                                                                                                                                     (Tropic.Step.inv_good q6 q11 q2 rfl false false) q67 :); have q69 := (Iff.mp
                                                                                                                                     (Tropic.Step.inv_good q6 q11 q2 rfl true true) (Tropic.Step.of_zero q6 q2 true q68) :);
                                                                                                                                     (@Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (HB.a_pos
                                                                                                                                        (Slot.I s)) q69 :)
                                                                                                                                   have q72 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q17 2 q11 27 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 3 q2 27 rfl rfl) rfl q71
                                                                                                                                   have q73 := Tropic.Mag.plus _ _ _ _ q66 _ (Tropic.Mag.ofUnit _ _ q65 _ q72)
                                                                                                                                   have q74 := Tropic.spot_intro q6 q17 4 (Tropic.Step.cost q6 (slotCap z)) 27 rfl rfl
                                                                                                                                   have q75 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q65 _ q64 (@Tropic.Mag.leftMark q6 q65 _ _
                                                                                                                                     (@Tropic.Mag.rootMark q6 q65)))
                                                                                                                                   have q76 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q75)
                                                                                                                                   have q77 := Tropic.spot_intro q6 q17 5 (slotCap z) 27 rfl rfl
                                                                                                                                   have q78 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q14.u) (slotCap z) q10) (@Iff.refl _) (@And.left _ _
                                                                                                                                     (@And.right _ _ (@gaps_slotCap z)))
                                                                                                                                   have q79 := Tropic.Mag.weak _ _ _ q35 _ _ q77 _ _ q74 (Tropic.Step.cost_lb q6 (slotCap z))
                                                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q78) (Tropic.Mag.twoMark q6 q65)
                                                                                                                                   have q80 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q74 q76) _ q79
                                                                                                                                   have q82 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 6 q13 27 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 2 q11 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 18 q12 27 rfl rfl)
                                                                                                                                     (Tropic.Op.subRow q6 q12 q11)
                                                                                                                                   have q83 := Tropic.spot_intro q6 q17 22 (2 * Slot.a s) 27 rfl rfl
                                                                                                                                   have q84 := Tropic.Op.scaleMul q6 2 q11 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q6 2)
                                                                                                                                   have q85 := Tropic.Lin.rscale _ _ _ _ q83 _ _ (Tropic.spot_intro q6 q17 2 q11 27 rfl rfl) _ _ q84
                                                                                                                                   have q86 := Tropic.Lin.rzPlus _ _ _ q85 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _
                                                                                                                                     (@Tropic.spot_intro q6 q17 23 q16 27 rfl rfl) _ _ q83 q12 _ (Tropic.spot_intro q6 q17 18 q12 27 rfl rfl)
                                                                                                                                     (@Tropic.Op.subRow q6 q12 _)))
                                                                                                                                   have q87 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q82 _ q86)
                                                                                                                                   have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q17 _ (@Tropic.Lin.rzNeg q6 q17 _ q82) 2) _
                                                                                                                                     (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.rzNeg q6 q17 _ q85) _ (@Tropic.Lin.radd q6 q17 q16 _
                                                                                                                                     (Tropic.spot_intro q6 q17 23 q16 27 rfl rfl) _ _ q83 q12 _ (Tropic.spot_intro q6 q17 18 q12 27 rfl rfl)
                                                                                                                                     (@Tropic.Op.subRow q6 q12 _)))
                                                                                                                                   have q96 := fun (q94 : ¬Tropic.Good q6 true false q13) => Iff.mp (Tropic.Op.ltNot q6 q11 q12) (HB.lt
                                                                                                                                     (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q12 q11) (@Tropic.Step.sign_cover q6 q13 q94))
                                                                                                                                   have q97 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q17 6 q13 27 rfl rfl)
                                                                                                                                     (Classical.byContradiction q96)
                                                                                                                                   have q98 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 6)) q97 2
                                                                                                                                   have q123 := Tropic.spot_intro q6 q17 24 (Tropic.Op.sub q6 q2 (slotCap z)) 27 rfl rfl
                                                                                                                                   have q124 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q2 (slotCap z))) (Tropic.Op.leSub q6 q2
                                                                                                                                     (slotCap z)) (And.left (@And.right _ _ qi1))
                                                                                                                                   have q129 := fun (q127 : Tropic.Good q6 true true q2) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11)
                                                                                                                                     (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                                                                                                     (Tropic.Step.inv_good q6 q11 q2 rfl true true) q127)
                                                                                                                                   have q131 := fun (q122 : ¬Tropic.Promo q6 true q2 (slotCap z)) => have q125 := (Tropic.Lin.plus _ _ _ _
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q77 q122)
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q123 q124) :);
                                                                                                                                     have q126 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q2 _ (@Tropic.Lin.radd q6 q17 _ _
                                                                                                                                     (@Tropic.spot_intro q6 q17 24 _ 27 rfl rfl) _ _ q77 q2 _ (Tropic.spot_intro q6 q17 3 q2 27 rfl rfl)
                                                                                                                                     (@Tropic.Op.subRow q6 q2 _))) _ q125 :);
                                                                                                                                     (Tropic.Lin.finish q6 q17 true q2 true (Tropic.Pack.spot (Nat.pow 27 3))
                                                                                                                                        (Tropic.spot_intro q6 q17 3 q2 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                        (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap
                                                                                                                                        (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                        (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))))) q126 0
                                                                                                                                        (@Tropic.checked q6 q17 _ 27 rfl rfl) q129 :)
                                                                                                                                   have q132 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q131)
                                                                                                                                   have q133 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q6 q17 3 q2 27 rfl rfl) _ _ q77 q132 q39
                                                                                                                                     (Tropic.Mag.twoMark q6 q65)
                                                                                                                                   have q135 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 0 q8 27 rfl rfl) _ _ q19 _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 18 q12 27 rfl rfl) (Tropic.Op.subRow q6 q12 (HB.b (Slot.I t)))
                                                                                                                                   have q136 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _
                                                                                                                                     (@Tropic.spot_intro q6 q17 25 _ 27 rfl rfl) _ _ q18 q11 _ (Tropic.spot_intro q6 q17 2 q11 27 rfl rfl)
                                                                                                                                     (@Tropic.Op.subRow q6 q11 _))) _ q135
                                                                                                                                   have q137 := Tropic.Lin.rzPlus _ _ _ q136 _ (@Tropic.Lin.rzPlus q6 q17 _
                                                                                                                                     (@Tropic.Lin.rzNeg q6 q17 _ q82) _ q20)
                                                                                                                                   have q138 := Tropic.spot_intro q6 q17 25 (Slot.a s - Slot.a t) 27 rfl rfl
                                                                                                                                   have q141 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q17 _
                                                                                                                                     (@Tropic.Lin.radd q6 q17 _ _ q138 _ _ q18 q11 _ (Tropic.spot_intro q6 q17 2 q11 27 rfl rfl)
                                                                                                                                     (@Tropic.Op.subRow q6 q11 _))) 2
                                                                                                                                   have q142 := Tropic.Lin.rzPlus _ _ _ q141 _ (@Tropic.Lin.rzPlus q6 q17 _ q135 _ q85)
                                                                                                                                   have q143 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _
                                                                                                                                     (Tropic.spot_intro q6 q17 23 q16 27 rfl rfl) _ _ q83 q12 _ (Tropic.spot_intro q6 q17 18 q12 27 rfl rfl)
                                                                                                                                     (@Tropic.Op.subRow q6 q12 _))) _ q26
                                                                                                                                   have q144 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q142 _ q143)
                                                                                                                                   have q158 := fun (q155 : Tropic.Good q6 false false q13) => have q156 := (@Iff.mpr _
                                                                                                                                     (Tropic.Good q6 true true q13) (Tropic.Op.leSub q6 q12 q11) (Tropic.Step.of_zero _ _ true q155) :);
                                                                                                                                     (Iff.mp (Tropic.Op.ltNot q6 q11 q12) (HB.lt (Slot.I s)) q156 :)
                                                                                                                                   have q163 := Tropic.spot_intro q6 q17 8 (floorWide z) 27 rfl rfl
                                                                                                                                   have q164 := @Iff.mp _ (¬Tropic.Cmp q6 (slotCap z) (floorWide z) q10) (@Iff.refl _) (@And.right _ _
                                                                                                                                     (@And.right _ _ (@gaps_slotCap z)))
                                                                                                                                   have q165 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (d z)) q14.bar q10) (@Iff.refl _) (@And.right _ _
                                                                                                                                     (@gaps_d z))
                                                                                                                                   have q166 := Tropic.Step.cmp_link q6 q64 q14.bar q10 (@And.right _ _ (@Settings.on_r q14))
                                                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q165)
                                                                                                                                   have q167 := Tropic.spot_intro q6 q17 9 (Tropic.Step.cost q6 (floorWide z)) 27 rfl rfl
                                                                                                                                   have q168 := Tropic.Mag.marked _ _ _ _ _ q167 (@Tropic.Mag.rightMark q6 q65 _ _ q75)
                                                                                                                                   have q169 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q14.u) (floorWide z) q10) (@Iff.refl _) (@And.left _ _
                                                                                                                                     (@And.right _ _ (@gaps_floorWide z)))
                                                                                                                                   have q170 := Tropic.Mag.weak _ _ _ q35 _ _ q163 _ _ q167 (Tropic.Step.cost_lb q6 (floorWide z))
                                                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q169) (Tropic.Mag.twoMark q6 q65)
                                                                                                                                   have q171 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q65 _ q63) _
                                                                                                                                     (Tropic.Mag.plus _ _ _ _ q168 _ q170)
                                                                                                                                   have q172 := Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 1 q10 27 rfl rfl) _ _ q163 q164 q166 _ q171 (@Tropic.checked q6 q17 _ 27 rfl rfl)
                                                                                                                                   have q173 := Tropic.spot_intro q6 q17 10 (Scale.v (d z)) 27 rfl rfl
                                                                                                                                   have q174 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide z) (Scale.v (d z)) q10) (@Iff.refl _) (@And.right _ _
                                                                                                                                     (@And.right _ _ (@gaps_floorWide z)))
                                                                                                                                   have q175 := Tropic.spot_intro q6 q17 11 (Tropic.Step.cost q6 (Scale.v (d z))) 27 rfl rfl
                                                                                                                                   have q176 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q65 _ q64 (@Tropic.Mag.leftMark q6 q65 _ _
                                                                                                                                     (@Tropic.Mag.rootMark q6 q65)))
                                                                                                                                   have q177 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q14.u) (Scale.v (d z)) q10) (@Iff.refl _) (@And.left _ _
                                                                                                                                     (@gaps_d z))
                                                                                                                                   have q178 := Tropic.Mag.weak _ _ _ q35 _ _ q173 _ _ q175 (Tropic.Step.cost_lb q6 (Scale.v (d z)))
                                                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q177) (Tropic.Mag.twoMark q6 q65)
                                                                                                                                   have q179 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q175 q176) _ q178
                                                                                                                                   have q180 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q65 _ q63) _ q179
                                                                                                                                   have q181 := Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 1 q10 27 rfl rfl) _ _ q173 q174 q166 _ q180 (@Tropic.checked q6 q17 _ 27 rfl rfl)
                                                                                                                                   have q183 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q14.bar 27 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 1 q10 27 rfl rfl) (@And.right _ _ (@Settings.on_r q14))
                                                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q165) (@Tropic.Mag.rightMark q6 q65 _ q64 (@Tropic.Mag.leftMark q6 q65 _ _
                                                                                                                                     (@Tropic.Mag.rootMark q6 q65)))
                                                                                                                                   have q184 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q10 27 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 12 q14.bar 27 rfl rfl) q165 q166 _ q183 (@Tropic.checked q6 q17 _ 27 rfl rfl)
                                                                                                                                   have q185 := Tropic.spot_intro q6 q17 13 (Scale.v q14.h) 27 rfl rfl
                                                                                                                                   have q186 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q14)))
                                                                                                                                   have q187 := @Iff.mp _ (¬Tropic.Cmp q6 q64 (Scale.v q14.h) q10) (@Iff.refl _) (And.left (And.right q186))
                                                                                                                                   have q188 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q17 14 _ 27 rfl rfl)
                                                                                                                                     (@Tropic.Mag.rightMark q6 q65 _ _ (@Tropic.Mag.rootMark q6 q65))
                                                                                                                                   have q189 := Tropic.Mag.plus _ _ _ _ q188 _ (@Tropic.Mag.weak q6 q17 q65 q35 _ _ q185 _ _
                                                                                                                                     (@Tropic.spot_intro q6 q17 14 _ 27 rfl rfl) (@Tropic.Step.cost_lb q6 _)
                                                                                                                                     (@Tropic.Step.cmp_z q6 q64 _ q10 q187) (Tropic.Mag.twoMark q6 q65))
                                                                                                                                   have q190 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q65 _ q63) _ q189
                                                                                                                                   have q191 := Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 1 q10 27 rfl rfl) _ _ q185 q187 q166 _ q190 (@Tropic.checked q6 q17 _ 27 rfl rfl)
                                                                                                                                   have q193 := Tropic.spot_intro q6 q17 15 (Scale.v q14.G) 27 rfl rfl
                                                                                                                                   have q194 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q75)
                                                                                                                                   have q195 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q17 16 _ 27 rfl rfl) q194
                                                                                                                                   have q196 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q14.h) (Scale.v q14.G) q10) (@Iff.refl _) (@And.right _ _
                                                                                                                                     (And.right q186))
                                                                                                                                   have q197 := Tropic.Mag.weak _ _ _ q35 _ _ q193 _ _ (@Tropic.spot_intro q6 q17 16 _ 27 rfl rfl)
                                                                                                                                     (Tropic.Step.cost_lb q6 (Scale.v q14.G)) (Tropic.Step.cmp_z _ _ _ _ q196) (Tropic.Mag.twoMark q6 q65)
                                                                                                                                   have q198 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q65 _ q63) _
                                                                                                                                     (Tropic.Mag.plus _ _ _ _ q195 _ q197)
                                                                                                                                   have q199 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q10 27 rfl rfl) _ _ q193
                                                                                                                                     (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q186))) q166 _ q198
                                                                                                                                     (@Tropic.checked q6 q17 _ 27 rfl rfl)
                                                                                                                                   have q208 := fun (q206 : Tropic.Good q6 true true q13) => Iff.mp (Tropic.Op.ltNot q6 q11 q12) (HB.lt
                                                                                                                                     (Slot.I s)) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q12 q11) q206)
                                                                                                                                   have q214 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q14.G) q10 q8) (@Iff.refl _) b
                                                                                                                                   have q215 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1))
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))))
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5))
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7))
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))))) 27 rfl rfl
                                                                                                                                   have q220 := fun (q1 : ¬0 < q3) => have q45 := (fun (q44 : ¬Tropic.Good q6 true true q3) => q1 (@Iff.mpr _ _
                                                                                                                                     (@Tropic.Op.ltNot q6 _ q3) q44) :); have q49 := (fun (q28 : Tropic.Promo q6 true q7 q12) =>
                                                                                                                                     have q36 := (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q28) q34 :); have q47 := (fun
                                                                                                                                     (q29 : Tropic.Good q6 true false q12) =>
                                                                                                                                     have q43 := (Tropic.Step.prod_sign q6 q12 q2 q3 rfl false false q29 (Classical.byContradiction q42) :);
                                                                                                                                     have q46 := (Tropic.Step.sign_zero _ _ q43 (Classical.byContradiction q45) :);
                                                                                                                                     (Tropic.Step.prod_nz q6 q12 q2 q3 rfl q36 q39 q46 :) :); (Tropic.Step.promo_sign _ _ _ _ q28
                                                                                                                                     (Tropic.Step.sign_cover _ _ q47) :) :); have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 18 q12 27 rfl rfl) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ q27
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) q50 :); have q61 := (fun
                                                                                                                                     (q4 : ¬Tropic.Promo q6 false q7 q8) => have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 0 q8 27 rfl rfl) q4 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 0)) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21)))
                                                                                                                                     (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q53 q55) :); (Tropic.Lin.finish q6 q17 true q7 true (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 7)) (@Tropic.spot_intro q6 _ 7 q7 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18)))))
                                                                                                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7))
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))))) 2))
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 19)) 2))))
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 20)))
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 21))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q56) 1
                                                                                                                                     (@Tropic.checked q6 q17 _ 27 rfl rfl) q59 :) :); have q62 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                                                                     (Classical.byContradiction q61) :); have q113 := (fun (q90 : ¬Tropic.Good q6 false false q16) =>
                                                                                                                                     have q103 := (fun (q101 : Tropic.Good q6 true false q16) => have q102 := (Tropic.Step.sign_zero _ _ q101
                                                                                                                                     (@Iff.mp _ _ (@Tropic.Op.leSub q6 q12 _) (@b_le s)) :); (q90 q102 :) :); have q105 := (fun
                                                                                                                                     (q91 : ¬Tropic.Promo q6 true q16 q12) => have q93 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 18 q12 27 rfl rfl) q91 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 18))) q93 _ q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                                                     (Tropic.Lin.ofZero _ _ true q16 _ q92) _ q99 :); (Tropic.Lin.finish q6 q17 true q16 false (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 23)) (Tropic.spot_intro q6 q17 23 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6))
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))))) 2)
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 2))))
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 22)))
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 6)) 2))) q100 0
                                                                                                                                     (@Tropic.checked q6 q17 _ 27 rfl rfl) q103 :) :); have q107 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                                                                     (Classical.byContradiction q105) :); have q111 := (fun (q106 : Tropic.Good q6 true false q12) =>
                                                                                                                                     have q108 := (Tropic.Step.prod_sign q6 q12 q2 q3 rfl false false q106 (Classical.byContradiction q42) :);
                                                                                                                                     have q109 := (Tropic.Step.sign_zero _ _ q108 (Classical.byContradiction q45) :);
                                                                                                                                     (Tropic.Step.prod_nz q6 q12 q2 q3 rfl (Tropic.Step.cmp_link _ q35 _ _ q107 q90) q39 q109 :) :);
                                                                                                                                     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q105) (Tropic.Step.sign_cover _ _ q111) :) :);
                                                                                                                                     have q115 := (fun (q89 : Tropic.Cmp q6 q35 q11 q16) => Tropic.Step.cmp_link _ _ _ _ q89 q71
                                                                                                                                     (Classical.byContradiction q113) :); have q116 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 23 q16 27 rfl rfl) q115 :); have q119 := (fun
                                                                                                                                     (q81 : ¬Tropic.Cmp q6 q35 q11 q13) => have q88 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 6 q13 27 rfl rfl) q81 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 6))) q88 (Tropic.Pack.spot (Nat.pow 27 23)) q116 :);
                                                                                                                                     (Tropic.Lin.finish q6 q17 true q11 true (Tropic.Pack.spot (Nat.pow 27 2))
                                                                                                                                     (Tropic.spot_intro q6 q17 2 q11 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 2)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 22))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 18))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 23)))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q117) 0
                                                                                                                                     (@Tropic.checked q6 q17 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (HB.a_pos
                                                                                                                                     (Slot.I s))) :) :); have q120 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 2 q11 27 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 q13 27 rfl rfl)
                                                                                                                                     (Classical.byContradiction q119) q71 (Tropic.Mag.twoMark q6 q65) :);
                                                                                                                                     have q121 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q6 q17 7 q7 27 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 0 q8 27 rfl rfl) q62 q34 (Tropic.Mag.twoMark q6 q65) :);
                                                                                                                                     have q146 := (Tropic.Step.of_zero _ _ false (Classical.byContradiction q113) :);
                                                                                                                                     have q147 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q17 23 q16 27 rfl rfl) q146 :);
                                                                                                                                     have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 23)) q147 (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 21))) (@Tropic.Lin.ofGood q6 q17 _ q8 _ _ _ q53 q55) :);
                                                                                                                                     have q150 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q61) :); have q152 := (fun
                                                                                                                                     (q140 : ¬Tropic.Promo q6 false q8 (Slot.a s - Slot.a t)) => have q145 := (Tropic.Lin.times _ _ _ _
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 25)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q138 q140) 2 :);
                                                                                                                                     have q149 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q144 _ q145) _ q148 :);
                                                                                                                                     (Tropic.Lin.finish q6 q17 true q8 false (Tropic.Pack.spot (Nat.pow 27 0))
                                                                                                                                     (Tropic.spot_intro q6 q17 0 q8 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 25)) (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))))
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 22)) 1) (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 22)))
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 20)) 1) (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 19)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 17))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 25)) 2)) (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))))) q149 0
                                                                                                                                     (@Tropic.checked q6 q17 _ 27 rfl rfl) q150 :) :); have q153 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                                                                     (Classical.byContradiction q152) :); have q154 := (Tropic.Step.cmp_link _ q35 _ _ q153
                                                                                                                                     (Tropic.Step.cmp_link _ q35 _ _ q62 q34) :); have q201 := (fun (q139 : Tropic.Promo q6 false q13
                                                                                                                                     (Slot.a s - Slot.a t)) => have q159 := (Tropic.Mag.weak _ _ _ q35 _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 6 q13 27 rfl rfl) _ _ q138 (Tropic.Step.promo_cmp _ _ _ _ q139) q158
                                                                                                                                     (Tropic.Mag.twoMark q6 q65) :); have q160 := (Tropic.Mag.plus _ _ _ _
                                                                                                                                     (@Tropic.Mag.plus q6 q17 q65 _ q79 _ q120) _ (Tropic.Mag.plus _ _ _ _ q133 _ q159) :);
                                                                                                                                     have q161 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q17 q65 _ q66 _ (@Tropic.Mag.plus q6 q17 q65 _
                                                                                                                                     (Tropic.Mag.ofUnit _ _ q65 _ q72) _ (Tropic.Mag.marked _ _ _ _ _ q74 q76))) _ q160 :);
                                                                                                                                     have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _ q138 _ _ (Tropic.spot_intro q6 q17 1 q10 27 rfl rfl)
                                                                                                                                     (@Iff.mp _ _ (@Iff.refl _) a) q154 _ q161 (@Tropic.checked q6 q17 _ 27 rfl rfl) :);
                                                                                                                                     have q182 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q162 q172) q181 :);
                                                                                                                                     have q192 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q182 q184) q191 :);
                                                                                                                                     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q192 q199) :) :);
                                                                                                                                     have q202 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q137) (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 25)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q138 q201) :);
                                                                                                                                     have q203 := (Tropic.Lin.ofGood _ _ true q13 true _ _ (Tropic.spot_intro q6 q17 0 q8 27 rfl rfl)
                                                                                                                                     (Tropic.Step.sign_cover _ _ q150) :); have q210 := (fun (q134 : ¬Tropic.Cmp q6 q35 q13 q7) =>
                                                                                                                                     have q204 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 7 q7 27 rfl rfl) q134 :);
                                                                                                                                     have q205 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q203
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q204 :); (Tropic.Lin.finish q6 q17 true q13 true
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.spot_intro q6 q17 6 q13 27 rfl rfl) (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 25)) (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))))) (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))))) (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 17)))))) (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))))
                                                                                                                                     (Tropic.Lin.plus _ _ _ _ _ q202 _ q205) 0 (@Tropic.checked q6 q17 _ 27 rfl rfl) q208 :) :);
                                                                                                                                     have q211 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 6 q13 27 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 7 q7 27 rfl rfl) (Classical.byContradiction q210) q158
                                                                                                                                     (Tropic.Mag.twoMark q6 q65) :); have q212 := (Tropic.Mag.plus _ _ _ _
                                                                                                                                     (Tropic.Mag.plus _ _ _ _ q120 _ q121) _ (Tropic.Mag.plus _ _ _ _ q133 _ q211) :);
                                                                                                                                     have q213 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q73 _ q80) _ q212 :);
                                                                                                                                     have q216 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q8 27 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q6 q17 1 q10 27 rfl rfl) q214 (Tropic.Step.cmp_link _ q35 _ _ q62 q34) _ q213 q215 :);
                                                                                                                                     have q217 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q216 q172) q181 :);
                                                                                                                                     have q218 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q217 q184) q191 :);
                                                                                                                                     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q218 q199) :)
                                                                                                                                   exact Classical.byContradiction q220)
                                                                                                                                | (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                   let q2 := (Slot.a t)⁻¹
                                                                                                                                   let q3 := Slot.b t * q2
                                                                                                                                   let q4 := HB.a (Slot.I t)
                                                                                                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                                   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                                                                   let q7 := HB.b (Slot.I t)
                                                                                                                                   let q8 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q7 q4) (Tropic.fork q6 1
                                                                                                                                     (fun h => q4) fun h => q7) }
                                                                                                                                   have q9 := Tropic.spot_intro q6 q8 0 (Tropic.Op.sub q6 q7 q4) 7 rfl rfl
                                                                                                                                   have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q6 q8 1 q4 7 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q6 q8 2 q7 7 rfl rfl) (Tropic.Op.subRow q6 q7 q4)
                                                                                                                                   have q11 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                                                                                                                   have q15 := fun (q13 : Tropic.Good q6 false false q2) => @Iff.mp (0 < q4) (¬Tropic.Good q6 true true q4)
                                                                                                                                     (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q4) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                                                                                                     (@Tropic.Step.inv_good q6 q4 q2 rfl _ _) (@Tropic.Step.of_zero q6 q2 _ q13))
                                                                                                                                   have q19 := fun (q17 : ¬Tropic.Good q6 true false q2) => @Iff.mp (0 < q4) (¬Tropic.Good q6 true true q4)
                                                                                                                                     (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q4) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                                                                                                     (@Tropic.Step.inv_good q6 q4 q2 rfl _ _) (@Tropic.Step.sign_cover q6 q2 q17))
                                                                                                                                   have q20 := Iff.mp (Tropic.Step.inv_good q6 q4 q2 rfl true false) (Classical.byContradiction q19)
                                                                                                                                   have q21 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q8 1 q4 7 rfl rfl) q20
                                                                                                                                   have q24 := fun (q22 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q7 q4)) => Iff.mp
                                                                                                                                     (Tropic.Op.ltNot q6 q4 q7) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q7 q4)
                                                                                                                                     (@Tropic.Step.sign_cover q6 _ q22))
                                                                                                                                   have q25 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 (Classical.byContradiction q24)
                                                                                                                                   have q26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 1)) q21 (Tropic.Pack.spot (Nat.pow 7 0)) q25
                                                                                                                                   have q27 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q8 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q10)) _ q26
                                                                                                                                   have q29 := fun (q16 : ¬Tropic.Good q6 true false q7) => Tropic.Lin.finish q6 q8 true q7 false
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q6 q8 2 q7 7 rfl rfl) (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                     (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 0)))) q27 0 (@Tropic.checked q6 q8 _ 7 rfl rfl) q16
                                                                                                                                   have q30 := Tropic.Step.prod_sign q6 q7 q2 q3 rfl false false (Classical.byContradiction q29)
                                                                                                                                     (Classical.byContradiction q19)
                                                                                                                                   have q39 := fun (q1 : ¬0 < q3) => have q32 := (fun (q31 : ¬Tropic.Good q6 true true q3) => q1 (@Iff.mpr _ _
                                                                                                                                     (@Tropic.Op.ltNot q6 _ q3) q31) :); have q33 := (Tropic.Step.sign_zero _ _ q30
                                                                                                                                     (Classical.byContradiction q32) :); have q34 := (fun (q12 : ¬Tropic.Good q6 false false q7) =>
                                                                                                                                     Tropic.Step.prod_nz q6 q7 q2 q3 rfl q12 q15 q33 :); have q35 := (Tropic.Step.of_zero q6 q7 true
                                                                                                                                     (Classical.byContradiction q34) :); have q36 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _
                                                                                                                                     (Tropic.spot_intro q6 q8 2 q7 7 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 7 2))) q36 (Tropic.Pack.spot (Nat.pow 7 0))
                                                                                                                                     (@Tropic.Lin.ofGood q6 q8 _ q4 _ _ _ q9 (Classical.byContradiction q24)) :);
                                                                                                                                     (Tropic.Lin.finish q6 q8 true q4 true (Tropic.Pack.spot (Nat.pow 7 1))
                                                                                                                                        (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                                                                                                                        (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                        (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q37) 0
                                                                                                                                        (@Tropic.checked q6 q8 _ 7 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q4) (HB.a_pos
                                                                                                                                     (Slot.I t))) :)
                                                                                                                                   exact Classical.byContradiction q39)
                                                                                                                                | (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                   rename_i qi1 qi2 _ _
                                                                                                                                   let q2 := z.toSettings
                                                                                                                                   let q3 := Slot.b s * (Slot.a s)⁻¹
                                                                                                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                                                   let q6 := HB.a (Slot.I s)
                                                                                                                                   let q7 := HB.a (Slot.I t)
                                                                                                                                   let q8 := Tropic.Step.one q5
                                                                                                                                   let q9 := (Slot.a t)⁻¹
                                                                                                                                   let q10 := slotCap z
                                                                                                                                   let q11 := Scale.v q2.G
                                                                                                                                   let q12 : (Tropic.Basis q5) := { base := 25, env := Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Slot.a s - Slot.a t) fun h => q7) (Tropic.fork q5 2 (fun h => q6) (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q6) fun h => HB.b (Slot.I s)))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q8) (Tropic.fork q5 6 (fun h => q3⁻¹) fun h => (Slot.a s)⁻¹)) (Tropic.fork q5 8 (fun h => q3) (Tropic.fork q5 9 (fun h => q9) fun h => Tropic.Step.cost q5 q10)))) (Tropic.fork q5 16
                                                                                                                                     (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => q10) (Tropic.fork q5 12 (fun h => floorWide z) fun h =>
                                                                                                                                     Tropic.Step.cost q5 (floorWide z))) (Tropic.fork q5 14 (fun h => Scale.v (d z)) (Tropic.fork q5 15
                                                                                                                                     (fun h => Tropic.Step.cost q5 (Scale.v (d z))) fun h => q2.bar))) (Tropic.fork q5 19 (Tropic.fork q5 17
                                                                                                                                     (fun h => Scale.v q2.h) (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => q11))
                                                                                                                                     (Tropic.fork q5 20 (fun h => Tropic.Step.cost q5 q11) (Tropic.fork q5 21 (fun h => Tropic.Op.sub q5 (HB.b
                                                                                                                                     (Slot.I s)) q10) fun h => Tropic.Op.sub q5 q9 q10)))) }
                                                                                                                                   have q13 := Tropic.spot_intro q5 q12 0 (Slot.a s - Slot.a t) 25 rfl rfl
                                                                                                                                   have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q5 q12 1 q7 25 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q5 q12 2 q6 25 rfl rfl) (Tropic.Op.subRow q5 q6 q7)
                                                                                                                                   have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q12 _ _
                                                                                                                                     (@Tropic.spot_intro q5 q12 3 _ 25 rfl rfl) q6 _ (Tropic.spot_intro q5 q12 2 q6 25 rfl rfl) _ _
                                                                                                                                     (@Tropic.spot_intro q5 q12 4 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ q6))
                                                                                                                                   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                                                                                                                   have q17 := Tropic.spot_intro q5 q12 4 (HB.b (Slot.I s)) 25 rfl rfl
                                                                                                                                   have q19 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                                                                   have q20 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (d z)) q2.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                                                                                                   have q21 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q2.bar q8 (And.left q19) (Tropic.Step.cmp_z _ _ _ _ q20)
                                                                                                                                   have q22 := Tropic.spot_intro q5 q12 7 ((Slot.a s)⁻¹) 25 rfl rfl
                                                                                                                                   let q24 := Tropic.Step.zero q5
                                                                                                                                   have q25 := Tropic.Step.inv_good q5 q6 ((Slot.a s)⁻¹) rfl true true
                                                                                                                                   have q26 := Tropic.Step.inv_good q5 q6 ((Slot.a s)⁻¹) rfl false false
                                                                                                                                   have q29 := fun (q23 : Tropic.Good q5 false false q6) => have q27 := (Tropic.Step.of_zero q5
                                                                                                                                     ((Slot.a s)⁻¹) true (Iff.mpr q26 q23) :);
                                                                                                                                     (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q24 q6) (HB.a_pos (Slot.I s))
                                                                                                                                        (Iff.mp q25 q27) :)
                                                                                                                                   have q30 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q12 2 q6 25 rfl rfl) _ _ q22 rfl q29
                                                                                                                                   let q31 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5
                                                                                                                                     (Tropic.Mag.join q5 q11 q10) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h)
                                                                                                                                   have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q12 _ _ (@Tropic.Mag.ofOne q5 q12 _
                                                                                                                                     (Tropic.spot_intro q5 q12 5 q8 25 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ q31 _ q30)
                                                                                                                                   have q34 := Tropic.Step.inv_good q5 q3 (q3⁻¹) rfl false false
                                                                                                                                   have q43 := fun (q39 : Tropic.Good q5 false false q7) => have q40 := (Iff.mpr
                                                                                                                                     (Tropic.Step.inv_good q5 q7 q9 rfl false false) q39 :); have q41 := (Iff.mp
                                                                                                                                     (Tropic.Step.inv_good q5 q7 q9 rfl true true) (Tropic.Step.of_zero q5 q9 true q40) :);
                                                                                                                                     (@Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q24 q7) (HB.a_pos (Slot.I t)) q41 :)
                                                                                                                                   have q44 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q12 1 q7 25 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q5 q12 9 q9 25 rfl rfl) rfl q43
                                                                                                                                   have q47 := Tropic.spot_intro q5 q12 10 (Tropic.Step.cost q5 q10) 25 rfl rfl
                                                                                                                                   have q48 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q31 _ _ (@Tropic.Mag.leftMark q5 q31 _ _
                                                                                                                                     (@Tropic.Mag.rootMark q5 q31)))
                                                                                                                                   have q49 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q48)
                                                                                                                                   have q50 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q47 q49) 2
                                                                                                                                   have q51 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q10 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                                                                                                                     (@gaps_slotCap z)))
                                                                                                                                   let q52 := Tropic.Step.two q5
                                                                                                                                   have q53 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q5 q12 11 q10 25 rfl rfl) _ _ q47
                                                                                                                                     (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q5 q31)
                                                                                                                                   have q54 := Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.times _ _ _ _ q53 2)
                                                                                                                                   have q57 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _
                                                                                                                                     (@Tropic.spot_intro q5 q12 21 _ 25 rfl rfl) q10 _ (Tropic.spot_intro q5 q12 11 q10 25 rfl rfl) _ _ q17
                                                                                                                                     (@Tropic.Op.subRow q5 _ q10)) _ q15)
                                                                                                                                   have q62 := fun (q60 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (HB.b (Slot.I s)) q6)) => Iff.mp
                                                                                                                                     (Tropic.Op.ltNot q5 q6 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q6)
                                                                                                                                     (@Tropic.Step.sign_cover q5 _ q60))
                                                                                                                                   have q63 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q5 q12 3 _ 25 rfl rfl)
                                                                                                                                     (Classical.byContradiction q62)
                                                                                                                                   have q64 := Tropic.spot_intro q5 q12 21 (Tropic.Op.sub q5 (HB.b (Slot.I s)) q10) 25 rfl rfl
                                                                                                                                   have q65 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (HB.b (Slot.I s)) q10)) (Tropic.Op.leSub q5
                                                                                                                                     (HB.b (Slot.I s)) q10) (@And.left _ _ qi1)
                                                                                                                                   have q66 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21)))
                                                                                                                                     (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q64 q65) (Tropic.Pack.spot (Nat.pow 25 3)) q63
                                                                                                                                   have q68 := fun (q56 : ¬Tropic.Promo q5 true q6 q10) => have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                                     (Tropic.spot_intro q5 q12 11 q10 25 rfl rfl) q56 :); have q59 := (Tropic.Lin.plus _ _ _ _ _ q57
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q58 :);
                                                                                                                                     (Tropic.Lin.finish q5 q12 true q6 true (Tropic.Pack.spot (Nat.pow 25 2))
                                                                                                                                        (Tropic.spot_intro q5 q12 2 q6 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 21)) (Tropic.Pack.spot
                                                                                                                                        (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap
                                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 2)))
                                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                        (Nat.pow 25 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21)))
                                                                                                                                        (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q66) 0
                                                                                                                                        (@Tropic.checked q5 q12 _ 25 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q24 q6) (HB.a_pos (Slot.I s))) :)
                                                                                                                                   have q69 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68)
                                                                                                                                   have q70 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q5 q12 2 q6 25 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q5 q12 11 q10 25 rfl rfl) q69 q29 (Tropic.Mag.twoMark q5 q31)
                                                                                                                                   have q73 := Tropic.spot_intro q5 q12 22 (Tropic.Op.sub q5 q9 q10) 25 rfl rfl
                                                                                                                                   have q74 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q9 q10)) (Tropic.Op.leSub q5 q9 q10)
                                                                                                                                     (And.left (@And.right _ _ qi2))
                                                                                                                                   have q79 := fun (q77 : Tropic.Good q5 true true q9) => @Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7)
                                                                                                                                     (Tropic.Op.ltNot q5 q24 q7) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                                                                                                     (Tropic.Step.inv_good q5 q7 q9 rfl true true) q77)
                                                                                                                                   have q81 := fun (q71 : ¬Tropic.Cmp q5 q52 q9 q10) => have q72 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                                                     (Tropic.spot_intro q5 q12 11 q10 25 rfl rfl) q71 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 25 11))) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22)))
                                                                                                                                     (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q73 q74) :); have q76 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                                                     (@Tropic.Lin.ofZero q5 q12 _ q9 _ (@Tropic.Lin.radd q5 q12 _ _
                                                                                                                                     (@Tropic.spot_intro q5 q12 22 _ 25 rfl rfl) q10 _ (Tropic.spot_intro q5 q12 11 q10 25 rfl rfl) q9 _
                                                                                                                                     (Tropic.spot_intro q5 q12 9 q9 25 rfl rfl) (@Tropic.Op.subRow q5 q9 q10))) _ q75 :);
                                                                                                                                     (Tropic.Lin.finish q5 q12 true q9 true (Tropic.Pack.spot (Nat.pow 25 9))
                                                                                                                                        (Tropic.spot_intro q5 q12 9 q9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                        (Tropic.Pack.spot (Nat.pow 25 22)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap
                                                                                                                                        (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                        (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))))) q76 0
                                                                                                                                        (@Tropic.checked q5 q12 _ 25 rfl rfl) q79 :)
                                                                                                                                   have q84 := fun (q82 : Tropic.Good q5 false false q9) => @Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7)
                                                                                                                                     (Tropic.Op.ltNot q5 q24 q7) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                                                                                                     (Tropic.Step.inv_good q5 q7 q9 rfl true true) (@Tropic.Step.of_zero q5 q9 _ q82))
                                                                                                                                   have q85 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 9 q9 25 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q5 q12 11 q10 25 rfl rfl) (Classical.byContradiction q81) q84
                                                                                                                                     (Tropic.Mag.twoMark q5 q31)
                                                                                                                                   have q89 := Tropic.spot_intro q5 q12 12 (floorWide z) 25 rfl rfl
                                                                                                                                   have q90 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (floorWide z) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _
                                                                                                                                     (@gaps_slotCap z)))
                                                                                                                                   have q91 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 5 q8 25 rfl rfl)
                                                                                                                                   have q92 := Tropic.spot_intro q5 q12 13 (Tropic.Step.cost q5 (floorWide z)) 25 rfl rfl
                                                                                                                                   have q93 := Tropic.Mag.marked _ _ _ _ _ q92 (@Tropic.Mag.rightMark q5 q31 _ _ q48)
                                                                                                                                   have q94 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) (floorWide z) q8) (@Iff.refl _) (@And.left _ _
                                                                                                                                     (@And.right _ _ (@gaps_floorWide z)))
                                                                                                                                   have q95 := Tropic.Mag.weak _ _ _ q52 _ _ q89 _ _ q92 (Tropic.Step.cost_lb q5 (floorWide z))
                                                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q5 q31)
                                                                                                                                   have q96 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q91) _ (Tropic.Mag.plus _ _ _ _ q93 _ q95)
                                                                                                                                   have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 5 q8 25 rfl rfl) _ _ q89 q90 q21 _ q96
                                                                                                                                     (@Tropic.checked q5 q12 _ 25 rfl rfl)
                                                                                                                                   have q98 := Tropic.spot_intro q5 q12 14 (Scale.v (d z)) 25 rfl rfl
                                                                                                                                   have q99 := @Iff.mp _ (¬Tropic.Cmp q5 (floorWide z) (Scale.v (d z)) q8) (@Iff.refl _) (@And.right _ _
                                                                                                                                     (@And.right _ _ (@gaps_floorWide z)))
                                                                                                                                   have q100 := Tropic.spot_intro q5 q12 15 (Tropic.Step.cost q5 (Scale.v (d z))) 25 rfl rfl
                                                                                                                                   have q101 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q31 _ _ (@Tropic.Mag.leftMark q5 q31 _ _
                                                                                                                                     (@Tropic.Mag.rootMark q5 q31)))
                                                                                                                                   have q102 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) (Scale.v (d z)) q8) (@Iff.refl _) (@And.left _ _
                                                                                                                                     (@gaps_d z))
                                                                                                                                   have q103 := Tropic.Mag.weak _ _ _ q52 _ _ q98 _ _ q100 (Tropic.Step.cost_lb q5 (Scale.v (d z)))
                                                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q102) (Tropic.Mag.twoMark q5 q31)
                                                                                                                                   have q104 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q100 q101) _ q103
                                                                                                                                   have q105 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q91) _ q104
                                                                                                                                   have q106 := Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                                     (Tropic.spot_intro q5 q12 5 q8 25 rfl rfl) _ _ q98 q99 q21 _ q105 (@Tropic.checked q5 q12 _ 25 rfl rfl)
                                                                                                                                   have q108 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 16 q2.bar 25 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q5 q12 5 q8 25 rfl rfl) (And.left q19) (Tropic.Step.cmp_z _ _ _ _ q20)
                                                                                                                                     (@Tropic.Mag.rightMark q5 q31 _ _ (@Tropic.Mag.leftMark q5 q31 _ _ (@Tropic.Mag.rootMark q5 q31)))
                                                                                                                                   have q109 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 5 q8 25 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q5 q12 16 q2.bar 25 rfl rfl) q20 q21 _ q108 (@Tropic.checked q5 q12 _ 25 rfl rfl)
                                                                                                                                   have q110 := Tropic.spot_intro q5 q12 17 (Scale.v q2.h) 25 rfl rfl
                                                                                                                                   have q111 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q12 18 _ 25 rfl rfl)
                                                                                                                                     (@Tropic.Mag.rightMark q5 q31 _ _ (@Tropic.Mag.rootMark q5 q31))
                                                                                                                                   have q112 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q2.h) q8) (@Iff.refl _) (@And.left _ _
                                                                                                                                     (@And.right _ _ q19))
                                                                                                                                   have q113 := Tropic.Mag.weak _ _ _ q52 _ _ q110 _ _ (@Tropic.spot_intro q5 q12 18 _ 25 rfl rfl)
                                                                                                                                     (Tropic.Step.cost_lb q5 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q112) (Tropic.Mag.twoMark q5 q31)
                                                                                                                                   have q114 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q91) _
                                                                                                                                     (Tropic.Mag.plus _ _ _ _ q111 _ q113)
                                                                                                                                   have q115 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 5 q8 25 rfl rfl) _ _ q110 (@Iff.mp _ _
                                                                                                                                     (@Iff.refl _) (@And.left _ _ (@And.right _ _ q19))) q21 _ q114 (@Tropic.checked q5 q12 _ 25 rfl rfl)
                                                                                                                                   have q117 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q48)
                                                                                                                                   have q118 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q12 20 _ 25 rfl rfl) q117
                                                                                                                                   have q119 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) q11 q8) (@Iff.refl _) (@And.right _ _
                                                                                                                                     (@And.right _ _ q19))
                                                                                                                                   have q120 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q5 q12 19 q11 25 rfl rfl) _ _
                                                                                                                                     (@Tropic.spot_intro q5 q12 20 _ 25 rfl rfl) (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_z _ _ _ _ q119)
                                                                                                                                     (Tropic.Mag.twoMark q5 q31)
                                                                                                                                   have q121 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q91) _
                                                                                                                                     (Tropic.Mag.plus _ _ _ _ q118 _ q120)
                                                                                                                                   have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 5 q8 25 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q5 q12 19 q11 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                                                                                     (@And.right _ _ q19))) q21 _ q121 (@Tropic.checked q5 q12 _ 25 rfl rfl)
                                                                                                                                   have q133 := fun (q126 : Tropic.Promo q5 false q7 (Slot.a s - Slot.a t)) =>
                                                                                                                                     have q127 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q126) q43 :);
                                                                                                                                     have q128 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q12 q31 _ (@Tropic.Mag.ofUnit q5 q12 q31 _
                                                                                                                                     (@Tropic.Mag.negUnit q5 q12 _ q91)) _ (@Tropic.Mag.plus q5 q12 q31 _ (Tropic.Mag.ofUnit _ _ q31 _ q44) _
                                                                                                                                     (Tropic.Mag.marked _ _ _ _ _ q47 q49))) _ (@Tropic.Mag.plus q5 q12 q31 _ q53 _
                                                                                                                                     (@Tropic.Mag.plus q5 q12 q31 _ q85 _ (@Tropic.Mag.weak q5 q12 q31 q52 q7 _
                                                                                                                                     (Tropic.spot_intro q5 q12 1 q7 25 rfl rfl) _ _ q13 (Tropic.Step.promo_cmp _ _ _ _ q126) q43
                                                                                                                                     (Tropic.Mag.twoMark q5 q31)))) :); have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _
                                                                                                                                     (Tropic.spot_intro q5 q12 5 q8 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) a) q127 _ q128
                                                                                                                                     (@Tropic.checked q5 q12 _ 25 rfl rfl) :); have q130 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                                                     (Tropic.Mag.joinOut _ _ _ _ q129 q97) q106 :); have q131 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                                                     (Tropic.Mag.joinOut _ _ _ _ q130 q109) q115 :);
                                                                                                                                     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q131 q122) :)
                                                                                                                                   have q134 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 0))
                                                                                                                                     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q13 q133) (Tropic.Pack.spot (Nat.pow 25 3))
                                                                                                                                     (@Tropic.Lin.ofGood q5 q12 _ q7 _ _ _ (@Tropic.spot_intro q5 q12 3 _ 25 rfl rfl)
                                                                                                                                     (Classical.byContradiction q62))
                                                                                                                                   have q136 := fun (q1 : ¬Scale.Mod q2.G q3⁻¹) => have q36 := (fun (q33 : Tropic.Good q5 false false q3) =>
                                                                                                                                     Tropic.Step.cmp_z q5 q11 (q3⁻¹) q8 q1 (Iff.mpr q34 q33) :);
                                                                                                                                     have q37 := (Tropic.Mag.ofMul _ _ _ _ q17 _ _ q22 _ _
                                                                                                                                     (Tropic.spot_intro q5 q12 8 q3 25 rfl rfl) rfl q36 :); have q38 := (Tropic.Mag.ofUnit _ _ q31 _
                                                                                                                                     (Tropic.Mag.negUnit _ _ _ q37) :); have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q12 q31 _
                                                                                                                                     (@Tropic.Mag.negUnit q5 q12 _ (@Tropic.Mag.ofInv q5 q12 q3 _ (Tropic.spot_intro q5 q12 8 q3 25 rfl rfl) _ _
                                                                                                                                     (Tropic.spot_intro q5 q12 6 (q3⁻¹) 25 rfl rfl) rfl q36))) _ (Tropic.Mag.ofUnit _ _ q31 _ q44) :);
                                                                                                                                     have q46 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q38 _ q45) :); have q124 := (fun
                                                                                                                                     (q18 : Tropic.Promo q5 true q7 (HB.b (Slot.I s))) => have q55 := (Tropic.Mag.weak _ _ _ q52 _ _
                                                                                                                                     (Tropic.spot_intro q5 q12 1 q7 25 rfl rfl) _ _ q17 (Tropic.Step.promo_cmp _ _ _ _ q18) q43
                                                                                                                                     (Tropic.Mag.twoMark q5 q31) :); have q86 := (Tropic.Mag.plus _ _ _ _ q55 _
                                                                                                                                     (Tropic.Mag.plus _ _ _ _ q70 _ q85) :); have q87 := (Tropic.Mag.plus _ _ _ _ q46 _
                                                                                                                                     (Tropic.Mag.plus _ _ _ _ q54 _ q86) :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                                     (Tropic.spot_intro q5 q12 5 q8 25 rfl rfl) _ _ (Tropic.spot_intro q5 q12 6 (q3⁻¹) 25 rfl rfl) q1 q21 _ q87
                                                                                                                                     (@Tropic.checked q5 q12 _ 25 rfl rfl) :); have q107 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                                                     (Tropic.Mag.joinOut _ _ _ _ q88 q97) q106 :); have q116 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                                                     (Tropic.Mag.joinOut _ _ _ _ q107 q109) q115 :); (Tropic.Mag.finish _ _
                                                                                                                                     (Tropic.Mag.joinOut _ _ _ _ q116 q122) :) :); have q125 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                                                     (Tropic.Lin.ofZero _ _ true q7 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))
                                                                                                                                     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q124) :);
                                                                                                                                     (Tropic.Lin.finish q5 q12 true q7 true (Tropic.Pack.spot (Nat.pow 25 1))
                                                                                                                                        (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
                                                                                                                                        (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))
                                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
                                                                                                                                        (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))))
                                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                        (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Lin.plus _ _ _ _ _ q125 _ q134) 0
                                                                                                                                        (@Tropic.checked q5 q12 _ 25 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q24 q7) (HB.a_pos (Slot.I t))) :)
                                                                                                                                   exact Classical.byContradiction q136))

theorem mu : s.mu =ₐ[z.G.v] t.mu := by
  exact h.near_t.mul h.ell (by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := z.toSettings
                                have q3 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                let q6 := Tropic.Step.one q5
                                have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (d z)) q2.bar q6) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                have q8 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q2.bar q6 (And.left q3) (Tropic.Step.cmp_z _ _ _ _ q7)
                                let q9 := slotCap z
                                have q10 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.G) q9) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r))
                                  (Scale.v q2.h))
                                have q11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                                have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                                have q13 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q9))
                                                                      (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => floorWide z) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (floorWide z)) fun h => Scale.v (d z))))
                                                                      (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (d z))) (Tropic.fork q5 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 11
                                  (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q9))) }) 2
                                  (Tropic.Step.cost q5 q9) 9 rfl rfl
                                have q14 := Tropic.Mag.marked _ _ _ _ _ q13 (Tropic.Mag.rightMark _ _ _ _ q12)
                                have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 9 rfl rfl))) _ q14
                                have q16 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q9 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                let q17 := Tropic.Step.two q5
                                have q18 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q9))
                                                                      (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => floorWide z) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (floorWide z)) fun h => Scale.v (d z))))
                                                                      (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (d z))) (Tropic.fork q5 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 11
                                  (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => Tropic.Op.sub q5
                                  (Slot.t s) q9))) }) 3 q9 9 rfl rfl
                                have q19 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.G) q9) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r))
                                  (Scale.v q2.h))
                                have q20 := Tropic.Mag.weak _ _ _ q17 _ _ q18 _ _ q13 (Tropic.Step.cost_lb q5 q9) (Tropic.Step.cmp_z _ _ _ _ q16) q19
                                have q22 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Slot.t s) q9)) (Tropic.Op.leSub q5 (Slot.t s) q9) (And.right (@And.right _ _ (@left z s t h)))
                                have q23 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q9))
                                                                      (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => floorWide z) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (floorWide z)) fun h => Scale.v (d z))))
                                                                      (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (d z))) (Tropic.fork q5 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 11
                                  (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q9))) }) 13
                                  (Tropic.Op.sub q5 (Slot.t s) q9) 9 rfl rfl
                                have q27 := fun (q21 : ¬Tropic.Promo q5 true (Slot.t s) q9) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (@Tropic.Lin.ofNotPromo q5 _ _ _ q9 _ q18 q21)
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 13))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q23 q22) :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ _ _ (@Tropic.Lin.radd q5 _ _ _
                                  (@Tropic.spot_intro q5 _ 13 _ 9 rfl rfl) q9 _ q18 _ _ (@Tropic.spot_intro q5 _ 1 _ 9 rfl rfl) (@Tropic.Op.subRow q5 _ q9))) _ q24 :);
                                  (Tropic.Lin.finish q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q9)) (Tropic.fork q5 4
                                                             (Tropic.fork q5 3 (fun h => q9) fun h => floorWide z) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q5 9 (Tropic.fork q5 7
                                     (fun h => Tropic.Step.cost q5 (Scale.v (d z))) (Tropic.fork q5 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h =>
                                     Scale.v q2.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q9))) }) true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 9 1))
                                     (@Tropic.spot_intro q5 _ 1 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 13)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 13))))) q25 0 (@Tropic.checked q5 _ _ 9 rfl rfl) (@Iff.mp _ _
                                  (@Tropic.Op.ltNot q5 _ _) (@Slot.t_pos s)) :)
                                have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
                                have q30 := Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (Slot.t s)
                                have q32 := fun (q29 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) q30 (Slot.t_pos s) (Tropic.Step.of_zero q5 (Slot.t s) true q29)
                                have q33 := Tropic.Mag.weak _ _ _ q17 _ _ (@Tropic.spot_intro q5 _ 1 _ 9 rfl rfl) _ _ q18 q28 q32 q19
                                have q34 := Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q20 _ q33)
                                have q35 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q9))
                                                                      (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => floorWide z) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (floorWide z)) fun h => Scale.v (d z))))
                                                                      (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (d z))) (Tropic.fork q5 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 11
                                  (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => Tropic.Op.sub q5
                                  (Slot.t s) q9))) }) 0 q6 9 rfl rfl
                                have q36 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q9))
                                                                      (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => floorWide z) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (floorWide z)) fun h => Scale.v (d z))))
                                                                      (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (d z))) (Tropic.fork q5 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 11
                                  (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q9))) }) 1
                                  (Slot.t s) 9 rfl rfl
                                have q37 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q9)) (Tropic.fork q5 4
                                                                   (Tropic.fork q5 3 (fun h => q9) fun h => floorWide z) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q5 9
                                  (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (d z))) (Tropic.fork q5 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5
                                  (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q9))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                have q39 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (floorWide z) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                have q40 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) (floorWide z) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                have q41 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q9))
                                                                      (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => floorWide z) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (floorWide z)) fun h => Scale.v (d z))))
                                                                      (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (d z))) (Tropic.fork q5 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 11
                                  (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q9))) }) 4
                                  (floorWide z) 9 rfl rfl
                                have q42 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q9))
                                                                      (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => floorWide z) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (floorWide z)) fun h => Scale.v (d z))))
                                                                      (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (d z))) (Tropic.fork q5 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 11
                                  (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q9))) }) 5
                                  (Tropic.Step.cost q5 (floorWide z)) 9 rfl rfl
                                have q43 := Tropic.Mag.weak _ _ _ q17 _ _ q41 _ _ q42 (Tropic.Step.cost_lb q5 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q40) q19
                                have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11))) _ q43
                                have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q35)) _ q44
                                have q46 := Tropic.Mag.forceOut _ _ _ _ _ _ q35 _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q39 q8 _ q45 (@Tropic.checked q5 _ _ 9 rfl rfl)
                                have q47 := @Iff.mp _ (¬Tropic.Cmp q5 (floorWide z) (Scale.v (d z)) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                have q48 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) (Scale.v (d z)) q6) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                have q49 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q9))
                                                                      (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => floorWide z) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (floorWide z)) fun h => Scale.v (d z))))
                                                                      (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (d z))) (Tropic.fork q5 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 11
                                  (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q9))) }) 6
                                  (Scale.v (d z)) 9 rfl rfl
                                have q50 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q9))
                                                                      (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => floorWide z) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (floorWide z)) fun h => Scale.v (d z))))
                                                                      (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (d z))) (Tropic.fork q5 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 11
                                  (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q9))) }) 7
                                  (Tropic.Step.cost q5 (Scale.v (d z))) 9 rfl rfl
                                have q51 := Tropic.Mag.weak _ _ _ q17 _ _ q49 _ _ q50 (Tropic.Step.cost_lb q5 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q48) q19
                                have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q11)) _ q51
                                have q53 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q35)) _ q52
                                have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ q35 _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) q47 q8 _ q53 (@Tropic.checked q5 _ _ 9 rfl rfl)
                                have q57 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q2.h) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q3))
                                have q58 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q9))
                                                                      (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => floorWide z) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (floorWide z)) fun h => Scale.v (d z))))
                                                                      (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (d z))) (Tropic.fork q5 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 11
                                  (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q9))) }) 9
                                  (Scale.v q2.h) 9 rfl rfl
                                have q59 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q9))
                                                                      (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => floorWide z) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (floorWide z)) fun h => Scale.v (d z))))
                                                                      (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (d z))) (Tropic.fork q5 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 11
                                  (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q9))) }) 10
                                  (Tropic.Step.cost q5 (Scale.v q2.h)) 9 rfl rfl
                                have q60 := Tropic.Mag.weak _ _ _ q17 _ _ q58 _ _ q59 (Tropic.Step.cost_lb q5 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q57) q19
                                have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 10 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q10)) _ q60
                                have q62 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q35)) _ q61
                                have q63 := Tropic.Mag.forceOut _ _ _ _ _ _ q35 _ _ (@Tropic.spot_intro q5 _ 9 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q3))) q8 _ q62 (@Tropic.checked q5 _ _ 9 rfl rfl)
                                have q64 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) (Scale.v q2.G) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q3))
                                have q65 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q9))
                                                                      (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => floorWide z) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (floorWide z)) fun h => Scale.v (d z))))
                                                                      (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (d z))) (Tropic.fork q5 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 11
                                  (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q9))) }) 11
                                  (Scale.v q2.G) 9 rfl rfl
                                have q66 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Slot.t s) fun h => Tropic.Step.cost q5 q9))
                                                                      (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q9) fun h => floorWide z) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (floorWide z)) fun h => Scale.v (d z))))
                                                                      (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Scale.v (d z))) (Tropic.fork q5 8 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 11
                                  (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => Tropic.Op.sub q5 (Slot.t s) q9))) }) 12
                                  (Tropic.Step.cost q5 (Scale.v q2.G)) 9 rfl rfl
                                have q67 := Tropic.Mag.weak _ _ _ q17 _ _ q65 _ _ q66 (Tropic.Step.cost_lb q5 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q64) q19
                                have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 12 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ q9 q12)) _ q67
                                have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q35)) _ q68
                                have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ q35 _ _ (@Tropic.spot_intro q5 _ 11 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q3))) q8 _ q69 (@Tropic.checked q5 _ _ 9 rfl rfl)
                                have q72 := fun (q1 : ¬Grow (Scale.v q2.G) (Slot.t s) 1) => have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q35 _ _ q36 q1 q8 _ q34 q37 :); have q55 := (Tropic.Mag.joinOut _ _ _ _
                                  (Tropic.Mag.joinOut _ _ _ _ q38 q46) q54 :); have q56 := (Tropic.Mag.joinOut _ _ _ _ q55 (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q35 _ _ (@Tropic.spot_intro q5 _ 8 _ 9 rfl rfl) q7 q8 _
                                  (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 8 _ 9 rfl rfl) q6 _ q35 (And.left q3) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)))
                                  (@Tropic.checked q5 _ _ 9 rfl rfl)) :); have q71 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q56 q63) q70 :); (Tropic.Mag.finish _ _ q71 :)
                                exact Classical.byContradiction q72)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                           let q2 := z.toSettings
                                                                           have q3 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                           let q6 := Tropic.Step.one q5
                                                                           have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q2.bar q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                           have q8 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q2.bar q6 (And.left q3) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                           let q10 := HB.ell (Slot.I s)
                                                                           have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q10) fun h => Tropic.Op.sub q5 q6 q10) }) 2
                                                                             (Tropic.Op.sub q5 q6 q10) 7 rfl rfl
                                                                           have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q10) fun h =>
                                                                             Tropic.Op.sub q5 q6 q10) }) 1 q10 7 rfl rfl
                                                                           have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q10) fun h =>
                                                                             Tropic.Op.sub q5 q6 q10) }) 0 q6 7 rfl rfl
                                                                           have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.subRow q5 q6 q10)
                                                                           have q15 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                                           have q18 := fun (q16 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q6 q10)) => @Iff.mp (q10 < 1) _ (Tropic.Op.ltNot q5 q10 q6) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                             (@Tropic.Op.leSub q5 q6 q10) (@Tropic.Step.sign_cover q5 _ q16))
                                                                           have q19 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q11 (Classical.byContradiction q18)
                                                                           have q22 := fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q10 q6) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                                             (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q9) (Tropic.Pack.spot (Nat.pow 7 2)) q19 :);
                                                                             (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q10) fun h => Tropic.Op.sub q5 q6 q10) }) true q10 true
                                                                                (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q10 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (@Iff.mp _ _
                                                                             (@Tropic.Op.ltNot q5 _ q10) (@HB.ell_pos _)) :)
                                                                           have q25 := fun (q23 : Tropic.Good q5 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q10)
                                                                             (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q5 q10 true q23)
                                                                           have q26 := Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q13 (Classical.byContradiction q22) q25 (Tropic.Mag.twoMark q5 (Scale.v q2.G))
                                                                           have q27 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q10) fun h => Tropic.Op.sub q5 q6 q10) })
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                                           have q29 := fun (q1 : ¬Grow (Scale.v q2.G) (Slot.ell s) 1) => have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q12 q1 q8 _ q26 q27 :);
                                                                             (Tropic.Mag.finish _ _ q28 :)
                                                                           exact Classical.byContradiction q29))

theorem nu : s.nu =ₐ[z.G.v] t.nu := by
  rcases h with ⟨_,_,_,a,b,d⟩
  unfold Slot.nu
  have i := inv_close a (by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             have q3 := Tropic.Op.ltNot ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                               (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (HB.a (Slot.I s))
                             have q4 := @Iff.mpr (0 < Slot.a s) (¬Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } true true (HB.a (Slot.I s))) q3 (@Iff.mp _ _ q3 (@HB.a_pos _))
                             exact Classical.byContradiction (fun (q1 : ¬0 < Slot.a s) => q1 q4))) (by 
                                      (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 _ _
                                       let q2 := z.toSettings
                                       let q3 := (Slot.a s)⁻¹
                                       have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                       let q7 := Tropic.Step.one q6
                                       have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.d z)) q2.bar q7) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                       have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                       have q10 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q2.G) (slotCap z)) (floorWide z)) (Scale.v (Params.d z)))
                                         (Scale.v q2.r)) (Scale.v q2.h))
                                       have q11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                                       have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                                       have q13 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z)))
                                                                             (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v
                                                                             (Params.d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h =>
                                         Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h =>
                                         Tropic.Op.sub q6 q3 (slotCap z)))) }) 2 (Tropic.Step.cost q6 (slotCap z)) 9 rfl rfl
                                       have q14 := Tropic.Mag.marked _ _ _ _ _ q13 (Tropic.Mag.rightMark _ _ _ _ q12)
                                       have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 9 rfl rfl))) _ q14
                                       have q16 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (slotCap z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                       let q17 := Tropic.Step.two q6
                                       have q18 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z)))
                                                                             (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v
                                                                             (Params.d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h =>
                                         Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h =>
                                         Tropic.Op.sub q6 q3 (slotCap z)))) }) 3 (slotCap z) 9 rfl rfl
                                       have q19 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q2.G) (slotCap z)) (floorWide z)) (Scale.v (Params.d z)))
                                         (Scale.v q2.r)) (Scale.v q2.h))
                                       have q20 := Tropic.Mag.weak _ _ _ q17 _ _ q18 _ _ q13 (Tropic.Step.cost_lb q6 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q16) q19
                                       have q22 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z)))
                                                                             (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v
                                                                             (Params.d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h =>
                                         Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h =>
                                         Tropic.Op.sub q6 q3 (slotCap z)))) }) 13 (Tropic.Op.sub q6 q3 (slotCap z)) 9 rfl rfl
                                       have q23 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 (slotCap z))) (Tropic.Op.leSub q6 q3 (slotCap z)) (And.left (@And.right _ _ qi1))
                                       have q27 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (HB.a (Slot.I s))
                                       have q29 := fun (q26 : Tropic.Good q6 true true q3) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q6 true true (HB.a (Slot.I s))) q27 (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                         (@Tropic.Step.inv_good q6 _ q3 rfl _ _) q26)
                                       have q31 := fun (q21 : ¬Tropic.Promo q6 true q3 (slotCap z)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (@Tropic.Lin.ofNotPromo q6 _ q3 _ _ _ q18 q21)
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 13))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q22 q23) :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ _ _
                                         (@Tropic.spot_intro q6 _ 13 _ 9 rfl rfl) _ _ q18 q3 _ (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ q24 :);
                                         (Tropic.Lin.finish q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z)))
                                                                    (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v
                                                                    (Params.d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h))
                                            (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h =>
                                            Tropic.Op.sub q6 q3 (slotCap z)))) }) true q3 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 9 13)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 9 13))))) q25 0 (@Tropic.checked q6 _ _ 9 rfl rfl) q29 :)
                                       have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                                       have q35 := fun (q33 : Tropic.Good q6 false false q3) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q6 true true (HB.a (Slot.I s))) q27 (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                         (@Tropic.Step.inv_good q6 _ q3 rfl _ _) (@Tropic.Step.of_zero q6 q3 _ q33))
                                       have q36 := Tropic.Mag.weak _ _ _ q17 _ _ (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) _ _ q18 q32 q35 q19
                                       have q37 := Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q20 _ q36)
                                       have q38 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z)))
                                                                             (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v
                                                                             (Params.d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h =>
                                         Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h =>
                                         Tropic.Op.sub q6 q3 (slotCap z)))) }) 0 q7 9 rfl rfl
                                       have q39 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z)))
                                                                             (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v
                                                                             (Params.d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h =>
                                         Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h =>
                                         Tropic.Op.sub q6 q3 (slotCap z)))) }) 1 q3 9 rfl rfl
                                       have q40 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z)))
                                                                          (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v
                                                                          (Params.d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h => Scale.v q2.h))
                                         (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h =>
                                         Tropic.Op.sub q6 q3 (slotCap z)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                       have q42 := @Iff.mp _ (¬Tropic.Cmp q6 (slotCap z) (floorWide z) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                       have q43 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (floorWide z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                       have q44 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z)))
                                                                             (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v
                                                                             (Params.d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h =>
                                         Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h =>
                                         Tropic.Op.sub q6 q3 (slotCap z)))) }) 4 (floorWide z) 9 rfl rfl
                                       have q45 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z)))
                                                                             (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v
                                                                             (Params.d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h =>
                                         Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h =>
                                         Tropic.Op.sub q6 q3 (slotCap z)))) }) 5 (Tropic.Step.cost q6 (floorWide z)) 9 rfl rfl
                                       have q46 := Tropic.Mag.weak _ _ _ q17 _ _ q44 _ _ q45 (Tropic.Step.cost_lb q6 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q43) q19
                                       have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11))) _ q46
                                       have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q47
                                       have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 4 _ 9 rfl rfl) q42 q9 _ q48 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                       have q50 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide z) (Scale.v (Params.d z)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                       have q51 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (Scale.v (Params.d z)) q7) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                       have q52 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z)))
                                                                             (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v
                                                                             (Params.d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h =>
                                         Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h =>
                                         Tropic.Op.sub q6 q3 (slotCap z)))) }) 6 (Scale.v (Params.d z)) 9 rfl rfl
                                       have q53 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z)))
                                                                             (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v
                                                                             (Params.d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h =>
                                         Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h =>
                                         Tropic.Op.sub q6 q3 (slotCap z)))) }) 7 (Tropic.Step.cost q6 (Scale.v (Params.d z))) 9 rfl rfl
                                       have q54 := Tropic.Mag.weak _ _ _ q17 _ _ q52 _ _ q53 (Tropic.Step.cost_lb q6 (Scale.v (Params.d z))) (Tropic.Step.cmp_z _ _ _ _ q51) q19
                                       have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 7 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q11)) _ q54
                                       have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q55
                                       have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 6 _ 9 rfl rfl) q50 q9 _ q56 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                       have q60 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                                       have q61 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z)))
                                                                             (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v
                                                                             (Params.d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h =>
                                         Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h =>
                                         Tropic.Op.sub q6 q3 (slotCap z)))) }) 9 (Scale.v q2.h) 9 rfl rfl
                                       have q62 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z)))
                                                                             (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v
                                                                             (Params.d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h =>
                                         Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h =>
                                         Tropic.Op.sub q6 q3 (slotCap z)))) }) 10 (Tropic.Step.cost q6 (Scale.v q2.h)) 9 rfl rfl
                                       have q63 := Tropic.Mag.weak _ _ _ q17 _ _ q61 _ _ q62 (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q60) q19
                                       have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 10 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q10)) _ q63
                                       have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q64
                                       have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 9 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))) q9 _ q65 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                       have q67 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) (Scale.v q2.G) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                                       have q68 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z)))
                                                                             (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v
                                                                             (Params.d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h =>
                                         Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h =>
                                         Tropic.Op.sub q6 q3 (slotCap z)))) }) 11 (Scale.v q2.G) 9 rfl rfl
                                       have q69 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Step.cost q6 (slotCap z)))
                                                                             (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => slotCap z) fun h => floorWide z) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v
                                                                             (Params.d z)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) (Tropic.fork q6 8 (fun h => q2.bar) fun h =>
                                         Scale.v q2.h)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v q2.G)) fun h =>
                                         Tropic.Op.sub q6 q3 (slotCap z)))) }) 12 (Tropic.Step.cost q6 (Scale.v q2.G)) 9 rfl rfl
                                       have q70 := Tropic.Mag.weak _ _ _ q17 _ _ q68 _ _ q69 (Tropic.Step.cost_lb q6 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q67) q19
                                       have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 12 _ 9 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ _ q12)) _ q70
                                       have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q38)) _ q71
                                       have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ (@Tropic.spot_intro q6 _ 11 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))) q9 _ q72 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                       have q75 := fun (q1 : ¬Scale.Mod q2.G q3) => have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q38 _ _ q39 q1 q9 _ q37 q40 :); have q58 := (Tropic.Mag.joinOut _ _ _ _
                                         (Tropic.Mag.joinOut _ _ _ _ q41 q49) q57 :); have q59 := (Tropic.Mag.joinOut _ _ _ _ q58 (@Tropic.Mag.forceOut q6 _ _ _ q7 _ q38 _ _ (@Tropic.spot_intro q6 _ 8 _ 9 rfl rfl) q8 q9 _
                                         (@Tropic.Mag.weak q6 _ _ _ _ _ (@Tropic.spot_intro q6 _ 8 _ 9 rfl rfl) q7 _ q38 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)))
                                         (@Tropic.checked q6 _ _ 9 rfl rfl)) :); have q74 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q59 q66) q73 :); (Tropic.Mag.finish _ _ q74 :)
                                       exact Classical.byContradiction q75))
  have j := inv_close b (by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                             have q4 := Tropic.Op.subRow q3 (HB.b (Slot.I s)) (HB.a (Slot.I s))
                             have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (HB.b (Slot.I s)) (HB.a (Slot.I s))) (Tropic.fork q3 1 (fun h => HB.a (Slot.I s)) fun h => HB.b (Slot.I s)) }) 0
                               (Tropic.Op.sub q3 (HB.b (Slot.I s)) (HB.a (Slot.I s))) 7 rfl rfl
                             have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (HB.b (Slot.I s)) (HB.a (Slot.I s))) (Tropic.fork q3 1 (fun h => HB.a (Slot.I s)) fun h => HB.b (Slot.I s)) }) 1
                               (HB.a (Slot.I s)) 7 rfl rfl
                             have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (HB.b (Slot.I s)) (HB.a (Slot.I s))) (Tropic.fork q3 1 (fun h => HB.a (Slot.I s)) fun h => HB.b (Slot.I s)) }) 2
                               (HB.b (Slot.I s)) 7 rfl rfl
                             have q8 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 q4)
                             have q9 := Tropic.Lin.ofZero _ _ true (HB.a (Slot.I s)) _ q8
                             have q14 := Tropic.Op.ltNot q3 (HB.a (Slot.I s)) (HB.b (Slot.I s))
                             have q16 := fun (q13 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (HB.b (Slot.I s)) (HB.a (Slot.I s)))) => Iff.mp q14 (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _)
                               (@Tropic.Step.sign_cover q3 _ q13))
                             have q17 := Tropic.Lin.ofGood _ _ _ (HB.a (Slot.I s)) _ _ _ q5 (Classical.byContradiction q16)
                             have q20 := fun (q1 : ¬0 < Slot.b s) => have q11 := (fun (q10 : ¬Tropic.Good q3 true true (HB.b (Slot.I s))) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q10) :); have q12 := (Tropic.Lin.ofGood _ _ _ (HB.a
                               (Slot.I s)) _ _ _ q7 (Classical.byContradiction q11) :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q12 (Tropic.Pack.spot (Nat.pow 7 0)) q17 :);
                               (Tropic.Lin.finish q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (HB.b (Slot.I s)) (HB.a (Slot.I s))) (Tropic.fork q3 1 (fun h => HB.a (Slot.I s)) fun h => HB.b (Slot.I s)) }) true (HB.a
                                  (Slot.I s)) true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                  (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0))))
                                  (Tropic.Lin.plus _ _ _ _ _ q9 _ q18) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ _) (@HB.a_pos _)) :)
                             exact Classical.byContradiction q20)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1 _
                                                                        let q2 := z.toSettings
                                                                        have q3 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                        let q6 := Tropic.Step.one q5
                                                                        have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Params.d z)) q2.bar q6) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                                        have q8 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q2.bar q6 (And.left q3) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                        let q10 := Scale.v q2.G
                                                                        have q11 := Tropic.Step.inv_good q5 (HB.b (Slot.I s)) ((Slot.b s)⁻¹) rfl false false
                                                                        let q14 := HB.a (Slot.I s)
                                                                        let q15 := (Slot.a s)⁻¹
                                                                        let q16 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => (Slot.b s)⁻¹)
                                                                                                           (Tropic.fork q5 2 (fun h => HB.b (Slot.I s)) (Tropic.fork q5 3 (fun h => q14) fun h => q15))) (Tropic.fork q5 6 (Tropic.fork q5 5
                                                                                                           (fun h => q15 - (Slot.a t)⁻¹) fun h => Tropic.Op.sub q5 (Slot.a t)⁻¹ (slotCap z)) (Tropic.fork q5 7 (fun h => slotCap z)
                                                                                                           (Tropic.fork q5 8 (fun h => (Slot.a t)⁻¹) fun h => Tropic.Step.cost q5 (slotCap z))))) (Tropic.fork q5 14 (Tropic.fork q5 11
                                                                          (Tropic.fork q5 10 (fun h => floorWide z) fun h => Tropic.Step.cost q5 (floorWide z)) (Tropic.fork q5 12 (fun h => Scale.v (Params.d z)) (Tropic.fork q5 13 (fun h =>
                                                                          Tropic.Step.cost q5 (Scale.v (Params.d z))) fun h => q2.bar))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5
                                                                          (Scale.v q2.h)) (Tropic.fork q5 17 (fun h => q10) (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q10) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q14)))) }
                                                                        have q17 := Tropic.spot_intro q5 q16 2 (HB.b (Slot.I s)) 15 rfl rfl
                                                                        have q18 := Tropic.spot_intro q5 q16 1 ((Slot.b s)⁻¹) 15 rfl rfl
                                                                        have q25 := fun (q21 : Tropic.Good q5 false false q14) => have q22 := (Iff.mpr (Tropic.Step.inv_good q5 q14 q15 rfl false false) q21 :); have q23 := (Iff.mp
                                                                          (Tropic.Step.inv_good q5 q14 q15 rfl true true) (Tropic.Step.of_zero q5 q15 true q22) :);
                                                                          (@Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q14) (HB.a_pos (Slot.I s)) q23 :)
                                                                        have q26 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q16 3 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) rfl q25
                                                                        have q27 := Tropic.Mag.ofUnit _ _ q10 _ q26
                                                                        have q28 := Tropic.spot_intro q5 q16 5 (q15 - (Slot.a t)⁻¹) 15 rfl rfl
                                                                        have q30 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 6 _ 15 rfl rfl) _ _
                                                                          (@Tropic.spot_intro q5 q16 7 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 8 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q16 _ _ q28 _ _
                                                                          (@Tropic.spot_intro q5 q16 8 _ 15 rfl rfl) q15 _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) (@Tropic.Op.subRow q5 q15 _)))
                                                                        have q31 := Tropic.spot_intro q5 q16 7 (slotCap z) 15 rfl rfl
                                                                        have q33 := Tropic.spot_intro q5 q16 9 (Tropic.Step.cost q5 (slotCap z)) 15 rfl rfl
                                                                        have q34 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q10 (slotCap z)) (floorWide z))
                                                                          (Scale.v (Params.d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                                        have q35 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34)
                                                                        have q36 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q35)
                                                                        have q37 := Tropic.Mag.marked _ _ _ _ _ q33 (Tropic.Mag.rightMark _ _ _ _ q36)
                                                                        have q38 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) (slotCap z) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                        let q39 := Tropic.Step.two q5
                                                                        have q40 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q10 (slotCap z)) (floorWide z))
                                                                          (Scale.v (Params.d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                                        have q41 := Tropic.Mag.weak _ _ _ q39 _ _ q31 _ _ q33 (Tropic.Step.cost_lb q5 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q38) q40
                                                                        have q43 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 19 _ 15 rfl rfl) q14 _
                                                                          (Tropic.spot_intro q5 q16 3 q14 15 rfl rfl) _ _ q17 (@Tropic.Op.subRow q5 _ q14)))
                                                                        have q46 := fun (q44 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (HB.b (Slot.I s)) q14)) => Iff.mp (Tropic.Op.ltNot q5 q14 (HB.b (Slot.I s))) (HB.lt (Slot.I s))
                                                                          (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q14) (@Tropic.Step.sign_cover q5 _ q44))
                                                                        have q47 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q5 q16 19 _ 15 rfl rfl) (Classical.byContradiction q46)
                                                                        have q50 := fun (q42 : ¬Tropic.Promo q5 true q14 (HB.b (Slot.I s))) => have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
                                                                          (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q42) (Tropic.Pack.spot (Nat.pow 15 19)) q47 :);
                                                                          (Tropic.Lin.finish q5 q16 true q14 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q16 3 q14 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.spot (Nat.pow 15 19)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q48) 0
                                                                             (@Tropic.checked q5 q16 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q14) (HB.a_pos (Slot.I s))) :)
                                                                        have q51 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50)
                                                                        have q52 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q5 q16 3 q14 15 rfl rfl) _ _ q17 q51 q25 q40
                                                                        have q55 := fun (q53 : Tropic.Good q5 false false q15) => @Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q14) (HB.a_pos
                                                                          (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q5 q14 q15 rfl true true) (@Tropic.Step.of_zero q5 q15 _ q53))
                                                                        have q60 := Tropic.spot_intro q5 q16 10 (floorWide z) 15 rfl rfl
                                                                        have q61 := @Iff.mp _ (¬Tropic.Cmp q5 (slotCap z) (floorWide z) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                        have q62 := Tropic.spot_intro q5 q16 11 (Tropic.Step.cost q5 (floorWide z)) 15 rfl rfl
                                                                        have q63 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) (floorWide z) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                        have q64 := Tropic.Mag.weak _ _ _ q39 _ _ q60 _ _ q62 (Tropic.Step.cost_lb q5 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q63) q40
                                                                        have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ _ _ (@Tropic.spot_intro q5 q16 11 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _
                                                                          (Tropic.Mag.leftMark _ _ _ _ q35))) _ q64
                                                                        have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.ofOne q5 q16 _ (Tropic.spot_intro q5 q16 0 q6 15 rfl rfl))) _ q65
                                                                        have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q6 15 rfl rfl) _ _ q60 q61 q8 _ q66 (@Tropic.checked q5 q16 _ 15 rfl rfl)
                                                                        have q68 := Tropic.spot_intro q5 q16 12 (Scale.v (Params.d z)) 15 rfl rfl
                                                                        have q69 := @Iff.mp _ (¬Tropic.Cmp q5 (floorWide z) (Scale.v (Params.d z)) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                        have q70 := Tropic.spot_intro q5 q16 13 (Tropic.Step.cost q5 (Scale.v (Params.d z))) 15 rfl rfl
                                                                        have q71 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) (Scale.v (Params.d z)) q6) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                                        have q72 := Tropic.Mag.weak _ _ _ q39 _ _ q68 _ _ q70 (Tropic.Step.cost_lb q5 (Scale.v (Params.d z))) (Tropic.Step.cmp_z _ _ _ _ q71) q40
                                                                        have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ _ _ (@Tropic.spot_intro q5 q16 13 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q35)) _ q72
                                                                        have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.ofOne q5 q16 _ (Tropic.spot_intro q5 q16 0 q6 15 rfl rfl))) _ q73
                                                                        have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q6 15 rfl rfl) _ _ q68 q69 q8 _ q74 (@Tropic.checked q5 q16 _ 15 rfl rfl)
                                                                        have q78 := Tropic.spot_intro q5 q16 15 (Scale.v q2.h) 15 rfl rfl
                                                                        have q79 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q2.h) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q3))
                                                                        have q80 := Tropic.Mag.weak _ _ _ q39 _ _ q78 _ _ (@Tropic.spot_intro q5 q16 16 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 (Scale.v q2.h))
                                                                          (Tropic.Step.cmp_z _ _ _ _ q79) q40
                                                                        have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ _ _ (@Tropic.spot_intro q5 q16 16 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q34)) _ q80
                                                                        have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.ofOne q5 q16 _ (Tropic.spot_intro q5 q16 0 q6 15 rfl rfl))) _ q81
                                                                        have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q6 15 rfl rfl) _ _ q78 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q3))) q8 _ q82
                                                                          (@Tropic.checked q5 q16 _ 15 rfl rfl)
                                                                        have q84 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) q10 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q3))
                                                                        have q85 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q5 q16 17 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 18 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 q10)
                                                                          (Tropic.Step.cmp_z _ _ _ _ q84) q40
                                                                        have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ q10 _ (@Tropic.spot_intro q5 q16 18 _ 15 rfl rfl) (@Tropic.Mag.leftMark q5 _ q10 _ q36)) _ q85
                                                                        have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.ofOne q5 q16 _ (Tropic.spot_intro q5 q16 0 q6 15 rfl rfl))) _ q86
                                                                        have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 17 q10 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                          (@And.right _ _ (@And.right _ _ q3))) q8 _ q87 (@Tropic.checked q5 q16 _ 15 rfl rfl)
                                                                        have q92 := Tropic.spot_intro q5 q16 6 (Tropic.Op.sub q5 (Slot.a t)⁻¹ (slotCap z)) 15 rfl rfl
                                                                        have q93 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Slot.a t)⁻¹ (slotCap z))) (Tropic.Op.leSub q5 ((Slot.a t)⁻¹) (slotCap z)) (And.left
                                                                          (@And.right _ _ qi1))
                                                                        have q97 := fun (q95 : Tropic.Good q5 true true q15) => @Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q14) (HB.a_pos
                                                                          (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q5 q14 q15 rfl true true) q95)
                                                                        have q104 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))))) 15 rfl rfl
                                                                        have q106 := fun (q1 : ¬Scale.Mod q2.G (Slot.b s)⁻¹) => have q13 := (fun (q9 : Tropic.Good q5 false false (HB.b (Slot.I s))) => Tropic.Step.cmp_z q5 q10
                                                                          ((Slot.b s)⁻¹) q6 q1 (Iff.mpr q11 q9) :); have q19 := (Tropic.Mag.ofInv _ _ _ _ q17 _ _ q18 (@Eq.refl (NSA.Obj.El (fixed ℝ)) ((Slot.b s)⁻¹)) q13 :);
                                                                          have q20 := (Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q19) :); have q90 := (fun (q32 : Tropic.Promo q5 true q15 (slotCap z)) =>
                                                                          have q56 := (Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) _ _ q31 (Tropic.Step.promo_cmp _ _ _ _ q32) q55 q40 :);
                                                                          have q57 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q37 _ q41) _ (Tropic.Mag.plus _ _ _ _ q52 _ q56) :); have q58 := (Tropic.Mag.plus _ _ _ _
                                                                          (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.ofOne q5 q16 _ (Tropic.spot_intro q5 q16 0 q6 15 rfl rfl))) _ (@Tropic.Mag.plus q5 q16 _ _
                                                                          (@Tropic.Mag.ofUnit q5 q16 _ _ (Tropic.Mag.negUnit _ _ _ q19)) _ (@Tropic.Mag.ofUnit q5 q16 _ _ q26))) _ q57 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                          (Tropic.spot_intro q5 q16 0 q6 15 rfl rfl) _ _ q18 q1 q8 _ q58 (@Tropic.checked q5 q16 _ 15 rfl rfl) :); have q76 := (Tropic.Mag.joinOut _ _ _ _
                                                                          (Tropic.Mag.joinOut _ _ _ _ q59 q67) q75 :); have q77 := (Tropic.Mag.joinOut _ _ _ _ q76 (@Tropic.Mag.forceOut q5 q16 _ _ q6 _
                                                                          (Tropic.spot_intro q5 q16 0 q6 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 14 _ 15 rfl rfl) q7 q8 _ (@Tropic.Mag.weak q5 q16 _ _ _ _
                                                                          (@Tropic.spot_intro q5 q16 14 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q16 0 q6 15 rfl rfl) (And.left q3) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                          (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34))) (@Tropic.checked q5 q16 _ 15 rfl rfl)) :); have q89 := (Tropic.Mag.joinOut _ _ _ _
                                                                          (Tropic.Mag.joinOut _ _ _ _ q77 q83) q88 :); (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 15 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q90) :); have q99 := (fun (q29 : ¬Tropic.Promo q5 true q15 (q15 - (Slot.a t)⁻¹)) =>
                                                                          have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q92 q93) (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q28 q29) :); (Tropic.Lin.finish q5 q16 true q15 true (Tropic.Pack.spot (Nat.pow 15 4))
                                                                          (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                          (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                          (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q91 _ q94) 0
                                                                          (@Tropic.checked q5 q16 _ 15 rfl rfl) q97 :) :); have q100 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q99) :);
                                                                          have q101 := (Tropic.Mag.strong _ _ q10 _ _ _ q28 _ _ (Tropic.spot_intro q5 q16 0 q6 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) i)
                                                                          (Tropic.Step.cmp_link _ q39 _ _ q100 q55) :); have q102 := (Tropic.Mag.plus _ _ _ _ q101 _ (@Tropic.Mag.plus q5 q16 q10 _ (@Tropic.Mag.weak q5 q16 q10 q39 q15 _
                                                                          (Tropic.spot_intro q5 q16 4 q15 15 rfl rfl) _ _ q28 q100 q55 (@Tropic.Mag.twoMark q5 q10)) _ (@Tropic.Mag.weak q5 q16 q10 q39 q14 _
                                                                          (Tropic.spot_intro q5 q16 3 q14 15 rfl rfl) _ _ q17 q51 q25 (@Tropic.Mag.twoMark q5 q10))) :); have q103 := (Tropic.Mag.plus _ _ _ _
                                                                          (Tropic.Mag.plus _ _ _ _ q20 _ q27) _ q102 :); have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q6 15 rfl rfl) _ _ q18 q1 q8 _ q103 q104 :);
                                                                          (Tropic.Mag.finish _ _ q105 :)
                                                                        exact Classical.byContradiction q106))
  exact d.mul (by (set_option backward.isDefEq.respectTransparency false in
                   let q2 := z.toSettings
                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                   let q6 := Tropic.Step.two q5
                   let q7 := (Slot.a s)⁻¹ - (Slot.b s)⁻¹ - ((Slot.a t)⁻¹ - (Slot.b t)⁻¹)
                   have q8 := Tropic.Op.subRow q5 ((Slot.a s)⁻¹) ((Slot.b s)⁻¹)
                   let q9 := Tropic.Step.one q5
                   have q10 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => (Slot.b s)⁻¹ - (Slot.b t)⁻¹) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                                         (Slot.a s)⁻¹ - (Slot.b s)⁻¹) fun h => (Slot.b s)⁻¹))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => (Slot.a s)⁻¹) fun h => (Slot.a t)⁻¹ - (Slot.b t)⁻¹) (Tropic.fork q5 7 (fun h =>
                     (Slot.b t)⁻¹) (Tropic.fork q5 8 (fun h => (Slot.a t)⁻¹) fun h => (Slot.a s)⁻¹ - (Slot.a t)⁻¹))) }) 3 ((Slot.a s)⁻¹ - (Slot.b s)⁻¹) 19 rfl rfl
                   have q11 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => (Slot.b s)⁻¹ - (Slot.b t)⁻¹) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                                         (Slot.a s)⁻¹ - (Slot.b s)⁻¹) fun h => (Slot.b s)⁻¹))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => (Slot.a s)⁻¹) fun h => (Slot.a t)⁻¹ - (Slot.b t)⁻¹) (Tropic.fork q5 7 (fun h =>
                     (Slot.b t)⁻¹) (Tropic.fork q5 8 (fun h => (Slot.a t)⁻¹) fun h => (Slot.a s)⁻¹ - (Slot.a t)⁻¹))) }) 4 ((Slot.b s)⁻¹) 19 rfl rfl
                   have q12 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => (Slot.b s)⁻¹ - (Slot.b t)⁻¹) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                                         (Slot.a s)⁻¹ - (Slot.b s)⁻¹) fun h => (Slot.b s)⁻¹))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => (Slot.a s)⁻¹) fun h => (Slot.a t)⁻¹ - (Slot.b t)⁻¹) (Tropic.fork q5 7 (fun h =>
                     (Slot.b t)⁻¹) (Tropic.fork q5 8 (fun h => (Slot.a t)⁻¹) fun h => (Slot.a s)⁻¹ - (Slot.a t)⁻¹))) }) 5 ((Slot.a s)⁻¹) 19 rfl rfl
                   have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q8)
                   have q14 := Tropic.Op.subRow q5 ((Slot.a t)⁻¹) ((Slot.b t)⁻¹)
                   have q15 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => (Slot.b s)⁻¹ - (Slot.b t)⁻¹) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                                         (Slot.a s)⁻¹ - (Slot.b s)⁻¹) fun h => (Slot.b s)⁻¹))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => (Slot.a s)⁻¹) fun h => (Slot.a t)⁻¹ - (Slot.b t)⁻¹) (Tropic.fork q5 7 (fun h =>
                     (Slot.b t)⁻¹) (Tropic.fork q5 8 (fun h => (Slot.a t)⁻¹) fun h => (Slot.a s)⁻¹ - (Slot.a t)⁻¹))) }) 6 ((Slot.a t)⁻¹ - (Slot.b t)⁻¹) 19 rfl rfl
                   have q16 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => (Slot.b s)⁻¹ - (Slot.b t)⁻¹) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                                         (Slot.a s)⁻¹ - (Slot.b s)⁻¹) fun h => (Slot.b s)⁻¹))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => (Slot.a s)⁻¹) fun h => (Slot.a t)⁻¹ - (Slot.b t)⁻¹) (Tropic.fork q5 7 (fun h =>
                     (Slot.b t)⁻¹) (Tropic.fork q5 8 (fun h => (Slot.a t)⁻¹) fun h => (Slot.a s)⁻¹ - (Slot.a t)⁻¹))) }) 7 ((Slot.b t)⁻¹) 19 rfl rfl
                   have q17 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => (Slot.b s)⁻¹ - (Slot.b t)⁻¹) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                                         (Slot.a s)⁻¹ - (Slot.b s)⁻¹) fun h => (Slot.b s)⁻¹))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => (Slot.a s)⁻¹) fun h => (Slot.a t)⁻¹ - (Slot.b t)⁻¹) (Tropic.fork q5 7 (fun h =>
                     (Slot.b t)⁻¹) (Tropic.fork q5 8 (fun h => (Slot.a t)⁻¹) fun h => (Slot.a s)⁻¹ - (Slot.a t)⁻¹))) }) 8 ((Slot.a t)⁻¹) 19 rfl rfl
                   have q18 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q14)
                   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 9 _ 19 rfl rfl) _ _ q17 _ _ q12 (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _
                     (@Tropic.spot_intro q5 _ 0 _ 19 rfl rfl) _ _ q16 _ _ q11 (@Tropic.Op.subRow q5 _ _)))
                   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q7 _ (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) _ _ q15 _ _ q10 (@Tropic.Op.subRow q5 _ _))) _ q19
                   have q21 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
                   have q25 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                   have q26 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q2.bar q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                   have q27 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q2.bar q9 (And.left q25) (Tropic.Step.cmp_z _ _ _ _ q26)
                   have q29 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => (Slot.b s)⁻¹ - (Slot.b t)⁻¹) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                                         (Slot.a s)⁻¹ - (Slot.b s)⁻¹) fun h => (Slot.b s)⁻¹))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => (Slot.a s)⁻¹) fun h => (Slot.a t)⁻¹ - (Slot.b t)⁻¹) (Tropic.fork q5 7 (fun h =>
                     (Slot.b t)⁻¹) (Tropic.fork q5 8 (fun h => (Slot.a t)⁻¹) fun h => (Slot.a s)⁻¹ - (Slot.a t)⁻¹))) }) 9 ((Slot.a s)⁻¹ - (Slot.a t)⁻¹) 19 rfl rfl
                   have q30 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => (Slot.b s)⁻¹ - (Slot.b t)⁻¹) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                                         (Slot.a s)⁻¹ - (Slot.b s)⁻¹) fun h => (Slot.b s)⁻¹))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => (Slot.a s)⁻¹) fun h => (Slot.a t)⁻¹ - (Slot.b t)⁻¹) (Tropic.fork q5 7 (fun h =>
                     (Slot.b t)⁻¹) (Tropic.fork q5 8 (fun h => (Slot.a t)⁻¹) fun h => (Slot.a s)⁻¹ - (Slot.a t)⁻¹))) }) 1 q9 19 rfl rfl
                   have q31 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.G) q9 ((Slot.a s)⁻¹ - (Slot.a t)⁻¹)) (@Iff.refl _) i
                   have q33 := Tropic.checked q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => (Slot.b s)⁻¹ - (Slot.b t)⁻¹) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                                      (Slot.a s)⁻¹ - (Slot.b s)⁻¹) fun h => (Slot.b s)⁻¹))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => (Slot.a s)⁻¹) fun h => (Slot.a t)⁻¹ - (Slot.b t)⁻¹) (Tropic.fork q5 7 (fun h =>
                     (Slot.b t)⁻¹) (Tropic.fork q5 8 (fun h => (Slot.a t)⁻¹) fun h => (Slot.a s)⁻¹ - (Slot.a t)⁻¹))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                   have q36 := Tropic.spot_intro q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => (Slot.b s)⁻¹ - (Slot.b t)⁻¹) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                                         (Slot.a s)⁻¹ - (Slot.b s)⁻¹) fun h => (Slot.b s)⁻¹))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => (Slot.a s)⁻¹) fun h => (Slot.a t)⁻¹ - (Slot.b t)⁻¹) (Tropic.fork q5 7 (fun h =>
                     (Slot.b t)⁻¹) (Tropic.fork q5 8 (fun h => (Slot.a t)⁻¹) fun h => (Slot.a s)⁻¹ - (Slot.a t)⁻¹))) }) 0 ((Slot.b s)⁻¹ - (Slot.b t)⁻¹) 19 rfl rfl
                   have q41 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.G) q9 ((Slot.b s)⁻¹ - (Slot.b t)⁻¹)) (@Iff.refl _) j
                   have q43 := Tropic.checked q5 ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => (Slot.b s)⁻¹ - (Slot.b t)⁻¹) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h =>
                                                      (Slot.a s)⁻¹ - (Slot.b s)⁻¹) fun h => (Slot.b s)⁻¹))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => (Slot.a s)⁻¹) fun h => (Slot.a t)⁻¹ - (Slot.b t)⁻¹) (Tropic.fork q5 7 (fun h =>
                     (Slot.b t)⁻¹) (Tropic.fork q5 8 (fun h => (Slot.a t)⁻¹) fun h => (Slot.a s)⁻¹ - (Slot.a t)⁻¹))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                   have q45 := fun (q1 : ¬AlmostEq (Scale.v q2.G) ((Slot.a s)⁻¹ - (Slot.b s)⁻¹) ((Slot.a t)⁻¹ - (Slot.b t)⁻¹)) => have q24 := (fun (q23 : ¬Tropic.Cmp q5 (Scale.v q2.G) q9 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :);
                     have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q27 :); have q35 := (fun (q22 : Tropic.Cmp q5 q6 q7 ((Slot.a s)⁻¹ - (Slot.a t)⁻¹)) => have q32 := (Tropic.Mag.plus _ _ _ _
                     (@Tropic.Mag.weak q5 _ _ _ q9 _ q30 q7 _ (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) (Classical.byContradiction q24) q27 (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q6 q7 _
                     (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) _ _ q29 q22 q28 (@Tropic.Mag.twoMark q5 _)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q30 q31 (Tropic.Step.cmp_link _ _ _ _ q22 q28) _ q32 q33 :);
                     (Tropic.Mag.finish _ _ q34 :) :); have q39 := (fun (q3 : ¬Tropic.Cmp q5 q6 q7 ((Slot.b s)⁻¹ - (Slot.b t)⁻¹)) => have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))
                     (Tropic.Lin.ofSmall _ _ false _ true _ _ q29 q35) (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q36 q3) :); (Tropic.Lin.finish q5
                     ({ base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => (Slot.b s)⁻¹ - (Slot.b t)⁻¹) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => (Slot.a s)⁻¹ - (Slot.b s)⁻¹)
                          fun h => (Slot.b s)⁻¹))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => (Slot.a s)⁻¹) fun h => (Slot.a t)⁻¹ - (Slot.b t)⁻¹) (Tropic.fork q5 7 (fun h => (Slot.b t)⁻¹) (Tropic.fork q5 8 (fun h => (Slot.a t)⁻¹)
                     fun h => (Slot.a s)⁻¹ - (Slot.a t)⁻¹))) }) false q7 true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
                     (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8)))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q37) 0 (@Tropic.checked q5 _ _ 19 rfl rfl) q28 :) :);
                     have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q28 :); have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ q9 _ q30 q7 _ (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl)
                     (Classical.byContradiction q24) q27 (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q6 q7 _ (@Tropic.spot_intro q5 _ 2 q7 19 rfl rfl) _ _ q36 (Classical.byContradiction q39) q28 (@Tropic.Mag.twoMark q5 _)) :);
                     have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q30 q41 q40 _ q42 q43 :); (Tropic.Mag.finish _ _ q44 :)
                   exact Classical.byContradiction q45)) (by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1 _
                                                              let q2 := z.toSettings
                                                              let q3 := Scale.v q2.G
                                                              have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                              let q7 := Tropic.Step.one q6
                                                              have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.d z)) q2.bar q7) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                              have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                              have q11 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                    (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                    fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) 3 (Tropic.Op.sub q6 (Slot.t t) (slotCap z)) 11 rfl rfl
                                                              have q12 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                    (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                    fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) 4 (slotCap z) 11 rfl rfl
                                                              have q13 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                    (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                    fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) 5 (Slot.t t) 11 rfl rfl
                                                              have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.subRow q6 (Slot.t t) (slotCap z))
                                                              have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 11 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q6 _ 1 _ 11 rfl rfl) (Tropic.Op.subRow q6 (Slot.t s) (Slot.t t))
                                                              have q16 := Tropic.Lin.ofZero _ _ true (Slot.t s) _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                                                              have q18 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q3 (slotCap z)) (floorWide z)) (Scale.v
                                                                (Params.d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                              have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
                                                              have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                                                              have q21 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                    (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                    fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) 6 (Tropic.Step.cost q6 (slotCap z)) 11 rfl rfl
                                                              have q22 := Tropic.Mag.marked _ _ _ _ _ q21 (Tropic.Mag.rightMark _ _ _ _ q20)
                                                              have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 11 rfl rfl))) _ q22
                                                              have q24 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (slotCap z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                              let q25 := Tropic.Step.two q6
                                                              have q26 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q3 (slotCap z)) (floorWide z)) (Scale.v
                                                                (Params.d z))) (Scale.v q2.r)) (Scale.v q2.h))
                                                              have q27 := Tropic.Mag.weak _ _ _ q25 _ _ q12 _ _ q21 (Tropic.Step.cost_lb q6 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q24) q26
                                                              have q29 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (Slot.t s)
                                                              have q31 := fun (q28 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) q29 (Slot.t_pos s) (Tropic.Step.of_zero q6
                                                                (Slot.t s) true q28)
                                                              have q34 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                    (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                    fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) 0 q7 11 rfl rfl
                                                              have q35 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                    (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                    fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) 1 (Slot.t s) 11 rfl rfl
                                                              have q36 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                 (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                 fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                              have q38 := @Iff.mp _ (¬Tropic.Cmp q6 (slotCap z) (floorWide z) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                              have q39 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (floorWide z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                              have q40 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                    (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                    fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) 7 (floorWide z) 11 rfl rfl
                                                              have q41 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                    (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                    fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) 8 (Tropic.Step.cost q6 (floorWide z)) 11 rfl rfl
                                                              have q42 := Tropic.Mag.weak _ _ _ q25 _ _ q40 _ _ q41 (Tropic.Step.cost_lb q6 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q39) q26
                                                              have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 8 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _
                                                                (Tropic.Mag.leftMark _ _ _ _ q19))) _ q42
                                                              have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q34)) _ q43
                                                              have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q6 _ 7 _ 11 rfl rfl) q38 q9 _ q44 (@Tropic.checked q6 _ _ 11 rfl rfl)
                                                              have q46 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide z) (Scale.v (Params.d z)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                              have q47 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (Scale.v (Params.d z)) q7) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                              have q48 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                    (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                    fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) 9 (Scale.v (Params.d z)) 11 rfl rfl
                                                              have q49 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                    (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                    fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) 10 (Tropic.Step.cost q6 (Scale.v (Params.d z))) 11 rfl rfl
                                                              have q50 := Tropic.Mag.weak _ _ _ q25 _ _ q48 _ _ q49 (Tropic.Step.cost_lb q6 (Scale.v (Params.d z))) (Tropic.Step.cmp_z _ _ _ _ q47) q26
                                                              have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 10 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q19)) _ q50
                                                              have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q34)) _ q51
                                                              have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q6 _ 9 _ 11 rfl rfl) q46 q9 _ q52 (@Tropic.checked q6 _ _ 11 rfl rfl)
                                                              have q56 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                                                              have q57 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                    (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                    fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) 12 (Scale.v q2.h) 11 rfl rfl
                                                              have q58 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                    (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                    fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) 13 (Tropic.Step.cost q6 (Scale.v q2.h)) 11 rfl rfl
                                                              have q59 := Tropic.Mag.weak _ _ _ q25 _ _ q57 _ _ q58 (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q56) q26
                                                              have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 13 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q18)) _ q59
                                                              have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q34)) _ q60
                                                              have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q6 _ 12 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))) q9 _ q61
                                                                (@Tropic.checked q6 _ _ 11 rfl rfl)
                                                              have q63 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q3 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                                                              have q64 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                    (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                    fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) 14 q3 11 rfl rfl
                                                              have q65 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                    (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                    fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) 15 (Tropic.Step.cost q6 q3) 11 rfl rfl
                                                              have q66 := Tropic.Mag.weak _ _ _ q25 _ _ q64 _ _ q65 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q63) q26
                                                              have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q3 _ (@Tropic.spot_intro q6 _ 15 _ 11 rfl rfl) (@Tropic.Mag.leftMark q6 _ q3 _ q20)) _ q66
                                                              have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q34)) _ q67
                                                              have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q6 _ 14 q3 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))) q9 _ q68
                                                                (@Tropic.checked q6 _ _ 11 rfl rfl)
                                                              have q73 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.Op.leSub q6 (Slot.t t) (slotCap z)) (And.right (@And.right _ _ qi1))
                                                              have q74 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                    (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                    fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) 2 (Slot.t s - Slot.t t) 11 rfl rfl
                                                              have q79 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q7 (Slot.t s - Slot.t t)) (@Iff.refl _) d
                                                              have q82 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2
                                                                                                 (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z)
                                                                                                 fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                                                (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h =>
                                                                q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                                                                Tropic.Step.cost q6 q3))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                              have q84 := fun (q1 : ¬Grow q3 (Slot.t s) 1) => have q71 := (fun (q17 : Tropic.Promo q6 true (Slot.t s) (slotCap z)) => have q32 := (Tropic.Mag.weak _ _ _ q25 _ _
                                                                (@Tropic.spot_intro q6 _ 1 _ 11 rfl rfl) _ _ q12 (Tropic.Step.promo_cmp _ _ _ _ q17) q31 q26 :); have q33 := (Tropic.Mag.plus _ _ _ _ q23 _
                                                                (Tropic.Mag.plus _ _ _ _ q27 _ q32) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q1 q9 _ q33 q36 :); have q54 := (Tropic.Mag.joinOut _ _ _ _
                                                                (Tropic.Mag.joinOut _ _ _ _ q37 q45) q53 :); have q55 := (Tropic.Mag.joinOut _ _ _ _ q54 (@Tropic.Mag.forceOut q6 _ _ _ q7 _ q34 _ _
                                                                (@Tropic.spot_intro q6 _ 11 _ 11 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q6 _ _ _ _ _ (@Tropic.spot_intro q6 _ 11 _ 11 rfl rfl) q7 _ q34 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18))) (@Tropic.checked q6 _ _ 11 rfl rfl)) :); have q70 := (Tropic.Mag.joinOut _ _ _ _
                                                                (Tropic.Mag.joinOut _ _ _ _ q55 q62) q69 :); (Tropic.Mag.finish _ _ q70 :) :); have q72 := (Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q12 q71) :); have q77 := (fun (q10 : ¬Tropic.Promo q6 true (Slot.t s) (Slot.t s - Slot.t t)) => have q75 := (Tropic.Lin.plus _ _ _ _
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q11 q73) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q74 q10) :); (Tropic.Lin.finish q6
                                                                ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t)
                                                                     fun h => Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h =>
                                                                     Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h =>
                                                                Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h)
                                                                fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h => Tropic.Step.cost q6 q3))) }) true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 11 1))
                                                                (@Tropic.spot_intro q6 _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                                (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot
                                                                (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q75) 0 (@Tropic.checked q6 _ _ 11 rfl rfl)
                                                                (@Iff.mp _ _ q29 (Slot.t_pos s)) :) :); have q78 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77) :);
                                                                have q80 := (Tropic.Mag.strong _ _ q3 _ _ _ q74 _ _ q34 q79 (Tropic.Step.cmp_link _ q25 _ _ q78 q31) :); have q81 := (Tropic.Mag.plus _ _ _ _ q80 _
                                                                (@Tropic.Mag.weak q6 _ q3 q25 _ _ q35 _ _ q74 q78 q31 (@Tropic.Mag.twoMark q6 q3)) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q1 q9 _ q81 q82 :);
                                                                (Tropic.Mag.finish _ _ q83 :)
                                                              exact Classical.byContradiction q84)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                         rename_i qi1 _
                                                                                                         let q2 := z.toSettings
                                                                                                         let q3 := Scale.v q2.G
                                                                                                         let q4 := (Slot.a s)⁻¹
                                                                                                         let q5 := q4 - (Slot.b s)⁻¹
                                                                                                         have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                         let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                                                         let q9 := q4 - (Slot.a t)⁻¹
                                                                                                         let q10 := slotCap z
                                                                                                         let q11 := Tropic.Step.one q8
                                                                                                         let q12 := HB.a (Slot.I s)
                                                                                                         have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                         let q14 := Tropic.Op.sub q8 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                                                                         let q15 := Tropic.Op.sub q8 (HB.b (Slot.I t)) (HB.a (Slot.I t))
                                                                                                         let q16 : (Tropic.Basis q8) := { base := 33, env := Tropic.fork q8 12 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h =>
                                                                                                                                            q9) (Tropic.fork q8 1 (fun h => q11) fun h => q10)) (Tropic.fork q8 3 (fun h => q4)
                                                                                                                                            (Tropic.fork q8 4 (fun h => Tropic.Op.sub q8 (Slot.a t)⁻¹ q10) fun h => (Slot.a t)⁻¹)))
                                                                                                                                            (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => Slot.b s - Slot.b t) (Tropic.fork q8 7 (fun h => q12)
                                                                                                                                            fun h => Tropic.Step.cost q8 q10)) (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => floorWide z)
                                                                                                                                            fun h => Tropic.Step.cost q8 (floorWide z)) (Tropic.fork q8 11 (fun h => Scale.v (Params.d z))
                                                                                                                                            fun h => Tropic.Step.cost q8 (Scale.v (Params.d z)))))) (Tropic.fork q8 19 (Tropic.fork q8 15
                                                                                                           (Tropic.fork q8 13 (fun h => q2.bar) (Tropic.fork q8 14 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q8 (Scale.v q2.h)))
                                                                                                           (Tropic.fork q8 17 (Tropic.fork q8 16 (fun h => q3) fun h => Tropic.Step.cost q8 q3) (Tropic.fork q8 18 (fun h => q5) fun h => HB.b
                                                                                                           (Slot.I s)))) (Tropic.fork q8 22 (Tropic.fork q8 20 (fun h => (Slot.b s)⁻¹) (Tropic.fork q8 21 (fun h => q14) fun h =>
                                                                                                           Slot.a s - Slot.a t)) (Tropic.fork q8 24 (Tropic.fork q8 23 (fun h => HB.a (Slot.I t)) fun h => HB.b (Slot.I t)) (Tropic.fork q8 25
                                                                                                           (fun h => 2 * Slot.a s) fun h => q15)))) }
                                                                                                         have q17 := Tropic.spot_intro q8 q16 4 (Tropic.Op.sub q8 (Slot.a t)⁻¹ q10) 33 rfl rfl
                                                                                                         have q18 := Tropic.spot_intro q8 q16 5 ((Slot.a t)⁻¹) 33 rfl rfl
                                                                                                         have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q8 q16 2 q10 33 rfl rfl) _ _ q18 (Tropic.Op.subRow q8
                                                                                                           ((Slot.a t)⁻¹) q10)
                                                                                                         have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 0 q9 33 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q8 q16 3 q4 33 rfl rfl)
                                                                                                           (Tropic.Op.subRow q8 q4 ((Slot.a t)⁻¹))
                                                                                                         have q21 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
                                                                                                         let q23 := Tropic.Step.two q8
                                                                                                         have q24 := Tropic.spot_intro q8 q16 6 (Slot.b s - Slot.b t) 33 rfl rfl
                                                                                                         have q26 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 _ _ q24 _ _
                                                                                                           (@Tropic.spot_intro q8 q16 24 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 19 _ 33 rfl rfl) (@Tropic.Op.subRow q8 _ _))) 2
                                                                                                         have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q16 _ (@Tropic.Lin.radd q8 q16 _ _
                                                                                                           (@Tropic.spot_intro q8 q16 22 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 23 _ 33 rfl rfl) q12 _
                                                                                                           (@Tropic.spot_intro q8 q16 7 q12 33 rfl rfl) (@Tropic.Op.subRow q8 q12 _)) 2) _ q26
                                                                                                         have q28 := Tropic.spot_intro q8 q16 25 (2 * Slot.a s) 33 rfl rfl
                                                                                                         have q29 := Tropic.Op.scaleMul q8 2 q12 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q8 2)
                                                                                                         have q30 := Tropic.Lin.rscale _ _ _ _ q28 _ _ (Tropic.spot_intro q8 q16 7 q12 33 rfl rfl) _ _ q29
                                                                                                         have q31 := Tropic.spot_intro q8 q16 19 (HB.b (Slot.I s)) 33 rfl rfl
                                                                                                         have q32 := Tropic.Op.subRow q8 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                                                                         have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 21 q14 33 rfl rfl) _ _ q28 _ _ q31 q32
                                                                                                         have q34 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q15 _
                                                                                                           (Tropic.spot_intro q8 q16 26 q15 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 23 _ 33 rfl rfl) _ _
                                                                                                           (@Tropic.spot_intro q8 q16 24 _ 33 rfl rfl) (@Tropic.Op.subRow q8 _ _))) 2
                                                                                                         have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q30) _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34)
                                                                                                         have q36 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q35)
                                                                                                         have q38 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                                         have q39 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (Params.d z)) q2.bar q11) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                                                                         have q40 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q2.bar q11 (And.left q38) (Tropic.Step.cmp_z _ _ _ _ q39)
                                                                                                         have q45 := fun (q41 : Tropic.Good q8 false false q12) => have q42 := (Iff.mpr (Tropic.Step.inv_good q8 q12 q4 rfl false false) q41 :);
                                                                                                           have q43 := (Iff.mp (Tropic.Step.inv_good q8 q12 q4 rfl true true) (Tropic.Step.of_zero q8 q4 true q42) :);
                                                                                                           (@Iff.mp (0 < q12) (¬Tropic.Good q8 true true q12) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q12) (HB.a_pos (Slot.I s)) q43 :)
                                                                                                         have q46 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q16 7 q12 33 rfl rfl) _ _ (Tropic.spot_intro q8 q16 3 q4 33 rfl rfl) rfl q45
                                                                                                         let q47 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q3 q10) (floorWide z))
                                                                                                           (Scale.v (Params.d z))) (Scale.v q2.r)) (Scale.v q2.h)
                                                                                                         have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q16 _ _ (@Tropic.Mag.ofOne q8 q16 _
                                                                                                           (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ q47 _ q46)
                                                                                                         have q49 := Tropic.spot_intro q8 q16 20 ((Slot.b s)⁻¹) 33 rfl rfl
                                                                                                         have q52 := Tropic.Lin.ofZero _ _ false q5 _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q5 _
                                                                                                           (Tropic.spot_intro q8 q16 18 q5 33 rfl rfl) _ _ q49 q4 _ (Tropic.spot_intro q8 q16 3 q4 33 rfl rfl) (@Tropic.Op.subRow q8 q4 _)))
                                                                                                         have q56 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl)
                                                                                                         have q57 := Tropic.spot_intro q8 q16 8 (Tropic.Step.cost q8 q10) 33 rfl rfl
                                                                                                         have q58 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q47 _ _ (@Tropic.Mag.leftMark q8 q47 _ _
                                                                                                           (@Tropic.Mag.rootMark q8 q47)))
                                                                                                         have q59 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q58)
                                                                                                         have q60 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q47 _ q56) _ (Tropic.Mag.marked _ _ _ _ _ q57 q59)
                                                                                                         have q61 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q10 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                                                         have q62 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q8 q16 2 q10 33 rfl rfl) _ _ q57 (Tropic.Step.cost_lb q8 q10)
                                                                                                           (Tropic.Step.cmp_z _ _ _ _ q61) (Tropic.Mag.twoMark q8 q47)
                                                                                                         have q66 := fun (q64 : Tropic.Good q8 false false q4) => @Iff.mp (0 < q12) (¬Tropic.Good q8 true true q12) (Tropic.Op.ltNot q8
                                                                                                           (Tropic.Step.zero q8) q12) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q8 q12 q4 rfl true true)
                                                                                                           (@Tropic.Step.of_zero q8 q4 _ q64))
                                                                                                         have q70 := Tropic.spot_intro q8 q16 9 (floorWide z) 33 rfl rfl
                                                                                                         have q71 := @Iff.mp _ (¬Tropic.Cmp q8 q10 (floorWide z) q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                                                         have q72 := Tropic.spot_intro q8 q16 10 (Tropic.Step.cost q8 (floorWide z)) 33 rfl rfl
                                                                                                         have q73 := Tropic.Mag.marked _ _ _ _ _ q72 (@Tropic.Mag.rightMark q8 q47 _ _ q58)
                                                                                                         have q74 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) (floorWide z) q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                                                                                           (@gaps_floorWide z)))
                                                                                                         have q75 := Tropic.Mag.weak _ _ _ q23 _ _ q70 _ _ q72 (Tropic.Step.cost_lb q8 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q74)
                                                                                                           (Tropic.Mag.twoMark q8 q47)
                                                                                                         have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q47 _ q56) _ (Tropic.Mag.plus _ _ _ _ q73 _ q75)
                                                                                                         have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) _ _ q70 q71 q40 _ q76
                                                                                                           (@Tropic.checked q8 q16 _ 33 rfl rfl)
                                                                                                         have q78 := Tropic.spot_intro q8 q16 11 (Scale.v (Params.d z)) 33 rfl rfl
                                                                                                         have q79 := @Iff.mp _ (¬Tropic.Cmp q8 (floorWide z) (Scale.v (Params.d z)) q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _
                                                                                                           (@gaps_floorWide z)))
                                                                                                         have q80 := Tropic.spot_intro q8 q16 12 (Tropic.Step.cost q8 (Scale.v (Params.d z))) 33 rfl rfl
                                                                                                         have q81 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q47 _ _ (@Tropic.Mag.leftMark q8 q47 _ _
                                                                                                           (@Tropic.Mag.rootMark q8 q47)))
                                                                                                         have q82 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) (Scale.v (Params.d z)) q11) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                                                                         have q83 := Tropic.Mag.weak _ _ _ q23 _ _ q78 _ _ q80 (Tropic.Step.cost_lb q8 (Scale.v (Params.d z))) (Tropic.Step.cmp_z _ _ _ _ q82)
                                                                                                           (Tropic.Mag.twoMark q8 q47)
                                                                                                         have q84 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q80 q81) _ q83
                                                                                                         have q85 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q47 _ q56) _ q84
                                                                                                         have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) _ _ q78 q79 q40 _ q85
                                                                                                           (@Tropic.checked q8 q16 _ 33 rfl rfl)
                                                                                                         have q88 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 13 q2.bar 33 rfl rfl) _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl)
                                                                                                           (And.left q38) (Tropic.Step.cmp_z _ _ _ _ q39) (@Tropic.Mag.rightMark q8 q47 _ _ (@Tropic.Mag.leftMark q8 q47 _ _
                                                                                                           (@Tropic.Mag.rootMark q8 q47)))
                                                                                                         have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) _ _
                                                                                                           (Tropic.spot_intro q8 q16 13 q2.bar 33 rfl rfl) q39 q40 _ q88 (@Tropic.checked q8 q16 _ 33 rfl rfl)
                                                                                                         have q90 := Tropic.spot_intro q8 q16 14 (Scale.v q2.h) 33 rfl rfl
                                                                                                         have q91 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q16 15 _ 33 rfl rfl) (@Tropic.Mag.rightMark q8 q47 _ _
                                                                                                           (@Tropic.Mag.rootMark q8 q47))
                                                                                                         have q92 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.r) (Scale.v q2.h) q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q38))
                                                                                                         have q93 := Tropic.Mag.weak _ _ _ q23 _ _ q90 _ _ (@Tropic.spot_intro q8 q16 15 _ 33 rfl rfl) (Tropic.Step.cost_lb q8 (Scale.v q2.h))
                                                                                                           (Tropic.Step.cmp_z _ _ _ _ q92) (Tropic.Mag.twoMark q8 q47)
                                                                                                         have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q47 _ q56) _ (Tropic.Mag.plus _ _ _ _ q91 _ q93)
                                                                                                         have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) _ _ q90 (@Iff.mp _ _ (@Iff.refl _)
                                                                                                           (@And.left _ _ (@And.right _ _ q38))) q40 _ q94 (@Tropic.checked q8 q16 _ 33 rfl rfl)
                                                                                                         have q97 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q58)
                                                                                                         have q98 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q16 17 _ 33 rfl rfl) q97
                                                                                                         have q99 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.h) q3 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q38))
                                                                                                         have q100 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q8 q16 16 q3 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 17 _ 33 rfl rfl)
                                                                                                           (Tropic.Step.cost_lb q8 q3) (Tropic.Step.cmp_z _ _ _ _ q99) (Tropic.Mag.twoMark q8 q47)
                                                                                                         have q101 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q47 _ q56) _ (Tropic.Mag.plus _ _ _ _ q98 _ q100)
                                                                                                         have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) _ _
                                                                                                           (Tropic.spot_intro q8 q16 16 q3 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q38))) q40 _ q101
                                                                                                           (@Tropic.checked q8 q16 _ 33 rfl rfl)
                                                                                                         have q107 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.a t)⁻¹ q10)) (Tropic.Op.leSub q8 ((Slot.a t)⁻¹) q10) (And.left
                                                                                                           (@And.right _ _ qi1))
                                                                                                         have q112 := fun (q110 : Tropic.Good q8 true true q4) => @Iff.mp (0 < q12) (¬Tropic.Good q8 true true q12) (Tropic.Op.ltNot q8
                                                                                                           (Tropic.Step.zero q8) q12) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q8 q12 q4 rfl true true) q110)
                                                                                                         have q124 := Tropic.Step.inv_good q8 (HB.b (Slot.I s)) ((Slot.b s)⁻¹) rfl false false
                                                                                                         have q131 := Tropic.spot_intro q8 q16 24 (HB.b (Slot.I t)) 33 rfl rfl
                                                                                                         have q132 := Tropic.Op.subRow q8 (HB.b (Slot.I s)) (HB.b (Slot.I t))
                                                                                                         have q133 := Tropic.Lin.radd _ _ _ _ q24 _ _ q131 _ _ q31 q132
                                                                                                         have q134 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 _ _
                                                                                                           (@Tropic.spot_intro q8 q16 22 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 23 _ 33 rfl rfl) q12 _
                                                                                                           (Tropic.spot_intro q8 q16 7 q12 33 rfl rfl) (@Tropic.Op.subRow q8 q12 _))) _ q133
                                                                                                         have q135 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzPlus q8 q16 _ (@Tropic.Lin.rzNeg q8 q16 _ q33) _
                                                                                                           (@Tropic.Lin.radd q8 q16 q15 _ (Tropic.spot_intro q8 q16 26 q15 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q16 23 _ 33 rfl rfl) _ _ q131
                                                                                                           (@Tropic.Op.subRow q8 _ _)))
                                                                                                         have q136 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q134 _ q135)
                                                                                                         have q137 := Tropic.spot_intro q8 q16 22 (Slot.a s - Slot.a t) 33 rfl rfl
                                                                                                         have q140 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q56)
                                                                                                         have q141 := Tropic.Mag.times _ _ _ _ q140 2
                                                                                                         have q142 := Tropic.Mag.ofUnit _ _ q3 _ q46
                                                                                                         have q162 := fun (q138 : Tropic.Promo q8 false q12 (Slot.a s - Slot.a t)) => have q139 := (Tropic.Step.cmp_link _ q23 _ _
                                                                                                           (Tropic.Step.promo_cmp _ _ _ _ q138) q45 :); have q150 := (fun (q144 : Tropic.Cmp q8 q23 q4 q10) =>
                                                                                                           have q145 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q16 q47 _ (@Tropic.Mag.ofUnit q8 q16 q47 _
                                                                                                           (Tropic.Mag.negUnit _ _ _ q56)) _ (@Tropic.Mag.plus q8 q16 q47 _ (Tropic.Mag.ofUnit _ _ q47 _ q46) _
                                                                                                           (Tropic.Mag.marked _ _ _ _ _ q57 q59))) _ (@Tropic.Mag.plus q8 q16 q47 _ q62 _ (@Tropic.Mag.plus q8 q16 q47 _
                                                                                                           (@Tropic.Mag.weak q8 q16 q47 q23 q4 _ (Tropic.spot_intro q8 q16 3 q4 33 rfl rfl) q10 _
                                                                                                           (Tropic.spot_intro q8 q16 2 q10 33 rfl rfl) q144 q66 (Tropic.Mag.twoMark q8 q47)) _ (@Tropic.Mag.weak q8 q16 q47 q23 q12 _
                                                                                                           (Tropic.spot_intro q8 q16 7 q12 33 rfl rfl) _ _ q137 (Tropic.Step.promo_cmp _ _ _ _ q138) q45 (Tropic.Mag.twoMark q8 q47)))) :);
                                                                                                           have q146 := (Tropic.Mag.forceOut _ _ _ _ _ _ q137 _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) (@Iff.mp _ _
                                                                                                           (@Iff.refl _) a) q139 _ q145 (@Tropic.checked q8 q16 _ 33 rfl rfl) :); have q147 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                           (Tropic.Mag.joinOut _ _ _ _ q146 q77) q86 :); have q148 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q147 q89) q95 :);
                                                                                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q148 q102) :) :); have q151 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                           (Tropic.spot_intro q8 q16 2 q10 33 rfl rfl) q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 2))) q151 :); have q156 := (fun (q143 : ¬Tropic.Promo q8 true q4 q9) => have q153 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                           (Tropic.spot_intro q8 q16 0 q9 33 rfl rfl) q143 :); have q154 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 4))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q17 q107) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q153 :);
                                                                                                           (Tropic.Lin.finish q8 q16 true q4 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q16 3 q4 33 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 0))))) (Tropic.Lin.plus _ _ _ _ _ q152 _ q154) 0 (@Tropic.checked q8 q16 _ 33 rfl rfl) q112 :) :);
                                                                                                           have q157 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q156) :); have q158 := (Tropic.Mag.strong _ _ q3 _ _ _
                                                                                                           (Tropic.spot_intro q8 q16 0 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) i)
                                                                                                           (Tropic.Step.cmp_link _ q23 _ _ q157 q66) :); have q159 := (Tropic.Mag.plus _ _ _ _ q158 _ (@Tropic.Mag.plus q8 q16 q3 _
                                                                                                           (@Tropic.Mag.weak q8 q16 q3 q23 q4 _ (Tropic.spot_intro q8 q16 3 q4 33 rfl rfl) q9 _
                                                                                                           (Tropic.spot_intro q8 q16 0 q9 33 rfl rfl) q157 q66 (@Tropic.Mag.twoMark q8 q3)) _ (@Tropic.Mag.weak q8 q16 q3 q23 q12 _
                                                                                                           (Tropic.spot_intro q8 q16 7 q12 33 rfl rfl) _ _ q137 (Tropic.Step.promo_cmp _ _ _ _ q138) q45 (@Tropic.Mag.twoMark q8 q3))) :);
                                                                                                           have q160 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q141 _ q142) _ q159 :);
                                                                                                           have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _ q137 _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) (@Iff.mp _ _
                                                                                                           (@Iff.refl _) a) q139 _ q160 (@Tropic.checked q8 q16 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q161 :)
                                                                                                         have q163 := Tropic.Lin.plus _ _ _ _ _ q136 (Tropic.Pack.spot (Nat.pow 33 22)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q137 q162)
                                                                                                         have q195 := Tropic.Op.ltNot q8 (HB.a (Slot.I t)) (HB.b (Slot.I t))
                                                                                                         have q197 := fun (q194 : ¬Tropic.Good q8 true false q15) => Iff.mp q195 (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 _ _)
                                                                                                           (@Tropic.Step.sign_cover q8 q15 q194))
                                                                                                         have q198 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q16 26 q15 33 rfl rfl) (Classical.byContradiction q197)
                                                                                                         have q199 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 26)) q198 2
                                                                                                         have q222 := Tropic.Op.leSub q8 (HB.b (Slot.I t)) (HB.a (Slot.I t))
                                                                                                         have q224 := fun (q221 : Tropic.Good q8 false false q15) => have q223 := (@Iff.mpr _ (Tropic.Good q8 true true q15) q222
                                                                                                           (Tropic.Step.of_zero _ _ true q221) :); (Iff.mp q195 (HB.lt (Slot.I t)) q223 :)
                                                                                                         have q245 := Tropic.Op.leSub q8 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                                                                         have q246 := @Iff.mp _ (Tropic.Good q8 true true q14) q245 (b_le s)
                                                                                                         have q247 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q16 21 q14 33 rfl rfl) q246
                                                                                                         have q252 := fun (q250 : Tropic.Good q8 true true q15) => Iff.mp q195 (HB.lt (Slot.I t)) (@Iff.mpr _ _ q222 q250)
                                                                                                         have q269 := Tropic.Mag.strong _ _ q3 _ _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) _ _
                                                                                                           (Tropic.spot_intro q8 q16 2 q10 33 rfl rfl) q61 q40
                                                                                                         have q271 := @Iff.mp _ (¬Tropic.Cmp q8 q3 q11 q9) (@Iff.refl _) i
                                                                                                         have q272 := Tropic.checked q8 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 2))))))) 33 rfl rfl
                                                                                                         have q274 := fun (q1 : ¬Grow q3 q5 1) => have q119 := (fun (q53 : Tropic.Cmp q8 q23 q5 q4) => have q63 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                           (Tropic.spot_intro q8 q16 18 q5 33 rfl rfl) _ _ (Tropic.spot_intro q8 q16 3 q4 33 rfl rfl) q53 (Tropic.Step.cmp_z q8 q3 q5 q11 q1)
                                                                                                           (Tropic.Mag.twoMark q8 q47) :); have q104 := (fun (q55 : Tropic.Cmp q8 q23 q4 q10) => have q67 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                           (Tropic.spot_intro q8 q16 3 q4 33 rfl rfl) _ _ (Tropic.spot_intro q8 q16 2 q10 33 rfl rfl) q55 q66 (Tropic.Mag.twoMark q8 q47) :);
                                                                                                           have q68 := (Tropic.Mag.plus _ _ _ _ q62 _ (Tropic.Mag.plus _ _ _ _ q63 _ q67) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                           (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) _ _ (Tropic.spot_intro q8 q16 18 q5 33 rfl rfl) q1 q40 _
                                                                                                           (Tropic.Mag.plus _ _ _ _ q60 _ q68) (@Tropic.checked q8 q16 _ 33 rfl rfl) :); have q87 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                           (Tropic.Mag.joinOut _ _ _ _ q69 q77) q86 :); have q96 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q89) q95 :);
                                                                                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q102) :) :); have q105 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                           (Tropic.spot_intro q8 q16 2 q10 33 rfl rfl) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 2))) q105 :); have q114 := (fun (q54 : ¬Tropic.Promo q8 true q4 q9) => have q108 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                           (Tropic.spot_intro q8 q16 0 q9 33 rfl rfl) q54 :); have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 4))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q17 q107) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q108 :);
                                                                                                           (Tropic.Lin.finish q8 q16 true q4 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q8 q16 3 q4 33 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 0))))) (Tropic.Lin.plus _ _ _ _ _ q106 _ q109) 0 (@Tropic.checked q8 q16 _ 33 rfl rfl) q112 :) :);
                                                                                                           have q115 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q114) :); have q116 := (Tropic.Mag.strong _ _ q3 _ _ _
                                                                                                           (Tropic.spot_intro q8 q16 0 q9 33 rfl rfl) _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) i)
                                                                                                           (Tropic.Step.cmp_link _ q23 _ _ q115 q66) :); have q117 := (Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.plus q8 q16 q3 _
                                                                                                           (@Tropic.Mag.weak q8 q16 q3 q23 q4 _ (Tropic.spot_intro q8 q16 3 q4 33 rfl rfl) q9 _
                                                                                                           (Tropic.spot_intro q8 q16 0 q9 33 rfl rfl) q115 q66 (@Tropic.Mag.twoMark q8 q3)) _ (@Tropic.Mag.weak q8 q16 q3 q23 q5 _
                                                                                                           (Tropic.spot_intro q8 q16 18 q5 33 rfl rfl) q4 _ (Tropic.spot_intro q8 q16 3 q4 33 rfl rfl) q53 (Tropic.Step.cmp_z q8 q3 q5 q11 q1)
                                                                                                           (@Tropic.Mag.twoMark q8 q3))) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) _ _
                                                                                                           (Tropic.spot_intro q8 q16 18 q5 33 rfl rfl) q1 q40 _ q117 (@Tropic.checked q8 q16 _ 33 rfl rfl) :);
                                                                                                           (Tropic.Mag.finish _ _ q118 :) :); have q120 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                                           (Tropic.spot_intro q8 q16 3 q4 33 rfl rfl) q119 :); have q123 := (fun (q51 : ¬Tropic.Cmp q8 q23 q5 (Slot.b s)⁻¹) =>
                                                                                                           have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q120 (Tropic.Pack.spot (Nat.pow 33 20))
                                                                                                           (Tropic.Lin.ofSmall _ _ false _ false _ _ q49 q51) :); (Tropic.Lin.finish q8 q16 false q5 true (Tropic.Pack.spot (Nat.pow 33 18))
                                                                                                           (Tropic.spot_intro q8 q16 18 q5 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.spot (Nat.pow 33 20)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q121) 0
                                                                                                           (@Tropic.checked q8 q16 _ 33 rfl rfl) (Tropic.Step.cmp_z q8 q3 q5 q11 q1) :) :); have q126 := (fun (q50 : Tropic.Good q8 false false
                                                                                                           (HB.b (Slot.I s))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q123) (Tropic.Step.cmp_z q8 q3 q5 q11 q1)
                                                                                                           (Iff.mpr q124 q50) :); have q127 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q31 _ _ q49 rfl q126) :);
                                                                                                           have q128 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q47 _ q127) _ (Tropic.Mag.marked _ _ _ _ _ q57 q59) :);
                                                                                                           have q261 := (fun (q22 : Tropic.Cmp q8 q23 q4 q10) => have q129 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                           (Tropic.spot_intro q8 q16 3 q4 33 rfl rfl) _ _ (Tropic.spot_intro q8 q16 2 q10 33 rfl rfl) q22 q66 (Tropic.Mag.twoMark q8 q47) :);
                                                                                                           have q171 := (fun (q164 : Tropic.Promo q8 true q12 (Slot.b s - Slot.b t)) => have q165 := (Tropic.Step.cmp_link _ q23 _ _
                                                                                                           (Tropic.Step.promo_cmp _ _ _ _ q164) q45 :); have q166 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q16 q47 _
                                                                                                           (@Tropic.Mag.ofUnit q8 q16 q47 _ (Tropic.Mag.negUnit _ _ _ q56)) _ (@Tropic.Mag.plus q8 q16 q47 _ (Tropic.Mag.ofUnit _ _ q47 _ q46) _
                                                                                                           (Tropic.Mag.marked _ _ _ _ _ q57 q59))) _ (@Tropic.Mag.plus q8 q16 q47 _ q62 _ (@Tropic.Mag.plus q8 q16 q47 _ q129 _
                                                                                                           (@Tropic.Mag.weak q8 q16 q47 q23 q12 _ (Tropic.spot_intro q8 q16 7 q12 33 rfl rfl) _ _ q24 (Tropic.Step.promo_cmp _ _ _ _ q164) q45
                                                                                                           (Tropic.Mag.twoMark q8 q47)))) :); have q167 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl)
                                                                                                           (@Iff.mp _ _ (@Iff.refl _) b) q165 _ q166 (@Tropic.checked q8 q16 _ 33 rfl rfl) :); have q168 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                           (Tropic.Mag.joinOut _ _ _ _ q167 q77) q86 :); have q169 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q168 q89) q95 :);
                                                                                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q169 q102) :) :); have q213 := (fun (q172 : Tropic.Cmp q8 q23 q12 q14) =>
                                                                                                           have q182 := (fun (q174 : Tropic.Promo q8 true q14 (HB.b (Slot.I s))) => have q175 := (Tropic.Mag.plus _ _ _ _ q129 _
                                                                                                           (@Tropic.Mag.plus q8 q16 q47 _ (@Tropic.Mag.weak q8 q16 q47 q23 q12 _ (Tropic.spot_intro q8 q16 7 q12 33 rfl rfl) q14 _
                                                                                                           (Tropic.spot_intro q8 q16 21 q14 33 rfl rfl) q172 q45 (Tropic.Mag.twoMark q8 q47)) _ (@Tropic.Mag.weak q8 q16 q47 q23 q14 _
                                                                                                           (Tropic.spot_intro q8 q16 21 q14 33 rfl rfl) _ _ q31 (@Tropic.Step.promo_cmp q8 q14 _ _ q174)
                                                                                                           (@Tropic.Step.cmp_link q8 q23 q12 q14 q172 q45) (Tropic.Mag.twoMark q8 q47))) :); have q176 := (Tropic.Mag.plus _ _ _ _
                                                                                                           (@Tropic.Mag.plus q8 q16 q47 _ q62 _ (@Tropic.Mag.weak q8 q16 q47 q23 q5 _ (Tropic.spot_intro q8 q16 18 q5 33 rfl rfl) _ _ q49
                                                                                                           (Classical.byContradiction q123) (Tropic.Step.cmp_z q8 q3 q5 q11 q1) (Tropic.Mag.twoMark q8 q47))) _ q175 :);
                                                                                                           have q177 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q48 _ q128) _ q176 :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                           (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) _ _ (Tropic.spot_intro q8 q16 18 q5 33 rfl rfl) q1 q40 _ q177
                                                                                                           (@Tropic.checked q8 q16 _ 33 rfl rfl) :); have q179 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q178 q77) q86 :);
                                                                                                           have q180 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q179 q89) q95 :); (Tropic.Mag.finish _ _
                                                                                                           (Tropic.Mag.joinOut _ _ _ _ q180 q102) :) :); have q183 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q16 _ q14 _
                                                                                                           (Tropic.Lin.rzPlus _ _ _ q27 _ q35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19)))
                                                                                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q182) :); have q191 := (fun (q184 : Tropic.Promo q8 true q14 (Slot.a s - Slot.a t)) =>
                                                                                                           have q185 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q184) (Tropic.Step.cmp_link _ _ _ _ q172 q45) :);
                                                                                                           have q186 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q16 q47 _ (@Tropic.Mag.ofUnit q8 q16 q47 _
                                                                                                           (Tropic.Mag.negUnit _ _ _ q56)) _ (@Tropic.Mag.plus q8 q16 q47 _ (Tropic.Mag.ofUnit _ _ q47 _ q46) _
                                                                                                           (Tropic.Mag.marked _ _ _ _ _ q57 q59))) _ (@Tropic.Mag.plus q8 q16 q47 _ (@Tropic.Mag.plus q8 q16 q47 _ q62 _ q129) _
                                                                                                           (@Tropic.Mag.plus q8 q16 q47 _ (@Tropic.Mag.weak q8 q16 q47 q23 q12 _ (Tropic.spot_intro q8 q16 7 q12 33 rfl rfl) q14 _
                                                                                                           (Tropic.spot_intro q8 q16 21 q14 33 rfl rfl) q172 q45 (Tropic.Mag.twoMark q8 q47)) _ (@Tropic.Mag.weak q8 q16 q47 q23 q14 _
                                                                                                           (Tropic.spot_intro q8 q16 21 q14 33 rfl rfl) _ _ q137 (Tropic.Step.promo_cmp _ _ _ _ q184) (Tropic.Step.cmp_link _ _ _ _ q172 q45)
                                                                                                           (Tropic.Mag.twoMark q8 q47)))) :); have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _ q137 _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl)
                                                                                                           (@Iff.mp _ _ (@Iff.refl _) a) q185 _ q186 (@Tropic.checked q8 q16 _ 33 rfl rfl) :); have q188 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                           (Tropic.Mag.joinOut _ _ _ _ q187 q77) q86 :); have q189 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q188 q89) q95 :);
                                                                                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q189 q102) :) :); have q192 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 22))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q137 q191) 2 :); have q203 := (fun
                                                                                                           (q201 : Tropic.Good q8 true false q14) => have q202 := (Tropic.Step.sign_zero _ _ q201 (@Iff.mp _ _ (@Tropic.Op.leSub q8 _ _)
                                                                                                           (@b_le s)) :); (Tropic.Step.cmp_link _ _ _ _ q172 q45 q202 :) :); have q205 := (fun (q173 : ¬Tropic.Promo q8 false q14
                                                                                                           (Slot.b s - Slot.b t)) => have q193 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 6))
                                                                                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q173) 2 :); have q200 := (Tropic.Lin.plus _ _ _ _ _ q192 _
                                                                                                           (Tropic.Lin.plus _ _ _ _ _ q193 _ q199) :); (Tropic.Lin.finish q8 q16 true q14 false (Tropic.Pack.spot (Nat.pow 33 21))
                                                                                                           (Tropic.spot_intro q8 q16 21 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 22)) (Tropic.Pack.spot (Nat.pow 33 23)))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19))))) 2))
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 25)) 1) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 21)) (Tropic.Pack.spot (Nat.pow 33 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19)))) (Tropic.Pack.times
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 26)) (Tropic.Pack.spot (Nat.pow 33 23)))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 24))))) 2)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19))))
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 22))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 6)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 26)) 2))))
                                                                                                           (Tropic.Lin.plus _ _ _ _ _ q183 _ q200) 0 (@Tropic.checked q8 q16 _ 33 rfl rfl) q203 :) :);
                                                                                                           have q206 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q205) :); have q207 := (Tropic.Step.cmp_link _ q23 _ _ q206
                                                                                                           (Tropic.Step.cmp_link _ _ _ _ q172 q45) :); have q208 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q16 q47 _
                                                                                                           (@Tropic.Mag.ofUnit q8 q16 q47 _ (Tropic.Mag.negUnit _ _ _ q56)) _ (@Tropic.Mag.plus q8 q16 q47 _ (Tropic.Mag.ofUnit _ _ q47 _ q46) _
                                                                                                           (Tropic.Mag.marked _ _ _ _ _ q57 q59))) _ (@Tropic.Mag.plus q8 q16 q47 _ (@Tropic.Mag.plus q8 q16 q47 _ q62 _ q129) _
                                                                                                           (@Tropic.Mag.plus q8 q16 q47 _ (@Tropic.Mag.weak q8 q16 q47 q23 q12 _ (Tropic.spot_intro q8 q16 7 q12 33 rfl rfl) q14 _
                                                                                                           (Tropic.spot_intro q8 q16 21 q14 33 rfl rfl) q172 q45 (Tropic.Mag.twoMark q8 q47)) _ (@Tropic.Mag.weak q8 q16 q47 q23 q14 _
                                                                                                           (Tropic.spot_intro q8 q16 21 q14 33 rfl rfl) _ _ q24 q206 (Tropic.Step.cmp_link _ _ _ _ q172 q45) (Tropic.Mag.twoMark q8 q47)))) :);
                                                                                                           have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) (@Iff.mp _ _
                                                                                                           (@Iff.refl _) b) q207 _ q208 (@Tropic.checked q8 q16 _ 33 rfl rfl) :); have q210 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                           (Tropic.Mag.joinOut _ _ _ _ q209 q77) q86 :); have q211 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q210 q89) q95 :);
                                                                                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q211 q102) :) :); have q214 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                                                                                           (Tropic.spot_intro q8 q16 21 q14 33 rfl rfl) q213 :); have q219 := (fun (q130 : ¬Tropic.Cmp q8 q23 q12 q15) =>
                                                                                                           have q215 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q16 26 q15 33 rfl rfl) q130 :);
                                                                                                           have q216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 21)) q214 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 26))) q215 :); have q217 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))
                                                                                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q171) _ q216 :); (Tropic.Lin.finish q8 q16 true q12 true (Tropic.Pack.spot (Nat.pow 33 7))
                                                                                                           (Tropic.spot_intro q8 q16 7 q12 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 22)) (Tropic.Pack.spot (Nat.pow 33 23))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 7)) 2))) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 21)) (Tropic.Pack.spot (Nat.pow 33 25)))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 26))
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 24))))))) (Tropic.Pack.spot (Nat.pow 33 22)))
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 21))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 26)))))) (Tropic.Lin.plus _ _ _ _ _ q163 _ q217) 0
                                                                                                           (@Tropic.checked q8 q16 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q12) (HB.a_pos (Slot.I s))) :) :);
                                                                                                           have q220 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 7 q12 33 rfl rfl) _ _
                                                                                                           (Tropic.spot_intro q8 q16 26 q15 33 rfl rfl) (Classical.byContradiction q219) q45 (Tropic.Mag.twoMark q8 q47) :); have q233 := (fun
                                                                                                           (q37 : Tropic.Promo q8 true q15 (HB.b (Slot.I s))) => have q225 := (Tropic.Mag.weak _ _ _ q23 _ _
                                                                                                           (Tropic.spot_intro q8 q16 26 q15 33 rfl rfl) _ _ q31 (Tropic.Step.promo_cmp _ _ _ _ q37) q224 (Tropic.Mag.twoMark q8 q47) :);
                                                                                                           have q226 := (Tropic.Mag.plus _ _ _ _ q129 _ (Tropic.Mag.plus _ _ _ _ q220 _ q225) :); have q227 := (Tropic.Mag.plus _ _ _ _
                                                                                                           (@Tropic.Mag.plus q8 q16 q47 _ q62 _ (@Tropic.Mag.weak q8 q16 q47 q23 q5 _ (Tropic.spot_intro q8 q16 18 q5 33 rfl rfl) _ _ q49
                                                                                                           (Classical.byContradiction q123) (Tropic.Step.cmp_z q8 q3 q5 q11 q1) (Tropic.Mag.twoMark q8 q47))) _ q226 :);
                                                                                                           have q228 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q48 _ q128) _ q227 :); have q229 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                           (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) _ _ (Tropic.spot_intro q8 q16 18 q5 33 rfl rfl) q1 q40 _ q228
                                                                                                           (@Tropic.checked q8 q16 _ 33 rfl rfl) :); have q230 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q229 q77) q86 :);
                                                                                                           have q231 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q230 q89) q95 :); (Tropic.Mag.finish _ _
                                                                                                           (Tropic.Mag.joinOut _ _ _ _ q231 q102) :) :); have q234 := (Tropic.Lin.plus _ _ _ _ _ q36 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 19))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q233) :); have q242 := (fun (q235 : Tropic.Promo q8 true q15
                                                                                                           (Slot.a s - Slot.a t)) => have q236 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q235) q224 :);
                                                                                                           have q237 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q16 q47 _ (@Tropic.Mag.ofUnit q8 q16 q47 _
                                                                                                           (Tropic.Mag.negUnit _ _ _ q56)) _ (@Tropic.Mag.plus q8 q16 q47 _ (Tropic.Mag.ofUnit _ _ q47 _ q46) _
                                                                                                           (Tropic.Mag.marked _ _ _ _ _ q57 q59))) _ (@Tropic.Mag.plus q8 q16 q47 _ (@Tropic.Mag.plus q8 q16 q47 _ q62 _ q129) _
                                                                                                           (@Tropic.Mag.plus q8 q16 q47 _ q220 _ (@Tropic.Mag.weak q8 q16 q47 q23 q15 _ (Tropic.spot_intro q8 q16 26 q15 33 rfl rfl) _ _ q137
                                                                                                           (Tropic.Step.promo_cmp _ _ _ _ q235) q224 (Tropic.Mag.twoMark q8 q47)))) :); have q238 := (Tropic.Mag.forceOut _ _ _ _ _ _ q137 _ _
                                                                                                           (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) a) q236 _ q237 (@Tropic.checked q8 q16 _ 33 rfl rfl) :);
                                                                                                           have q239 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q238 q77) q86 :); have q240 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                           (Tropic.Mag.joinOut _ _ _ _ q239 q89) q95 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q240 q102) :) :);
                                                                                                           have q243 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 22)))
                                                                                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q137 q242) 2 :); have q254 := (fun (q25 : ¬Tropic.Promo q8 false q15 (Slot.b s - Slot.b t)) =>
                                                                                                           have q244 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q25) 2 :);
                                                                                                           have q248 := (Tropic.Lin.plus _ _ _ _ _ q244 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 21))) q247 :);
                                                                                                           have q249 := (Tropic.Lin.plus _ _ _ _ _ q234 _ (Tropic.Lin.plus _ _ _ _ _ q243 _ q248) :); (Tropic.Lin.finish q8 q16 true q15 true
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 26)) (Tropic.spot_intro q8 q16 26 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 22)) (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 24))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 19))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 21)) (Tropic.Pack.spot (Nat.pow 33 25))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 19)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 26))
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 24))))) 2)))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 19)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 22))) 2) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 6)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 21)))))) q249 1
                                                                                                           (@Tropic.checked q8 q16 _ 33 rfl rfl) q252 :) :); have q255 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q254) :);
                                                                                                           have q256 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q16 q47 _ (@Tropic.Mag.ofUnit q8 q16 q47 _
                                                                                                           (Tropic.Mag.negUnit _ _ _ q56)) _ (@Tropic.Mag.plus q8 q16 q47 _ (Tropic.Mag.ofUnit _ _ q47 _ q46) _
                                                                                                           (Tropic.Mag.marked _ _ _ _ _ q57 q59))) _ (@Tropic.Mag.plus q8 q16 q47 _ (@Tropic.Mag.plus q8 q16 q47 _ q62 _ q129) _
                                                                                                           (@Tropic.Mag.plus q8 q16 q47 _ q220 _ (@Tropic.Mag.weak q8 q16 q47 q23 q15 _
                                                                                                           (Tropic.spot_intro q8 q16 26 q15 33 rfl rfl) _ _ q24 q255 q224 (Tropic.Mag.twoMark q8 q47)))) :);
                                                                                                           have q257 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) b)
                                                                                                           (Tropic.Step.cmp_link _ q23 _ _ q255 q224) _ q256 (@Tropic.checked q8 q16 _ 33 rfl rfl) :); have q258 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                           (Tropic.Mag.joinOut _ _ _ _ q257 q77) q86 :); have q259 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q258 q89) q95 :);
                                                                                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q259 q102) :) :); have q262 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                           (Tropic.spot_intro q8 q16 2 q10 33 rfl rfl) q261 :); have q263 := (Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 2))) q262 :); have q267 := (fun (q6 : ¬Tropic.Promo q8 true q4 q9) => have q264 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                           (Tropic.spot_intro q8 q16 0 q9 33 rfl rfl) q6 :); have q265 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 4))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q17 q107) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q264 :);
                                                                                                           (Tropic.Lin.finish q8 q16 true q4 true (Tropic.Pack.spot (Nat.pow 33 3)) (@Tropic.spot_intro q8 _ 3 q4 33 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                           (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 33 0))))) (Tropic.Lin.plus _ _ _ _ _ q263 _ q265) 0 (@Tropic.checked q8 q16 _ 33 rfl rfl) q112 :) :);
                                                                                                           have q268 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q267) :); have q270 := (Tropic.Mag.plus _ _ _ _ q269 _
                                                                                                           (@Tropic.Mag.plus q8 q16 q3 _ (@Tropic.Mag.weak q8 q16 q3 q23 q4 _ (Tropic.spot_intro q8 q16 3 q4 33 rfl rfl) q9 _
                                                                                                           (Tropic.spot_intro q8 q16 0 q9 33 rfl rfl) q268 q66 (@Tropic.Mag.twoMark q8 q3)) _ (@Tropic.Mag.strong q8 q16 q3 q23 q10 _
                                                                                                           (Tropic.spot_intro q8 q16 2 q10 33 rfl rfl) q4 _ (Tropic.spot_intro q8 q16 3 q4 33 rfl rfl) q261
                                                                                                           (Tropic.Step.cmp_z _ _ _ _ q61))) :); have q273 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 0 q9 33 rfl rfl) _ _
                                                                                                           (Tropic.spot_intro q8 q16 1 q11 33 rfl rfl) q271 (Tropic.Step.cmp_link _ q23 _ _ q268 q66) _ q270 q272 :);
                                                                                                           (Tropic.Mag.finish _ _ q273 :)
                                                                                                         exact Classical.byContradiction q274))

set_option maxHeartbeats 4000000 in
theorem self : s.self =ₐ[z.G.v] t.self := by
  have e := h.ell
  have n := h.nu
  rcases h with ⟨_,_,_,_,_,d⟩
  have l : hlog (2/s.ell) =ₐ[z.G.v] hlog (2/t.ell) := by
    apply log_close <;> (first
                         | (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q3 := 2 / Slot.ell s
                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                            let q6 := Tropic.Step.zero q5
                            let q9 := HB.ell (Slot.I s)
                            let q10 := Tropic.Op.inv q5 q9
                            have q11 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.divRow q5 2 q9) (Tropic.Op.castRow q5 2)
                            have q12 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q5)))
                            have q13 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q12 (@Eq.refl Bool true)
                            have q14 := Tropic.X.NF.scale q5 q10 q3 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps
                              (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q10 (nat_lit 1)
                              (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) 0 2 1 0 (@Eq.refl Bool true) q11 (Tropic.X.NF.atom q5 q10) q13
                            have q16 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                            have q20 := fun (q8 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q10 q3) => have q15 := (Tropic.X.D.small q5 false q10 false q3 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩)
                              (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) q14 q8 :); have q17 := (Tropic.X.D.donePos _ _ _ _
                              (Tropic.X.D.scale _ _ _ _ _ _ _ _ q15 q16) (Tropic.X.NF.atom q5 q10) :); have q18 := (Iff.mp (Tropic.Step.inv_good q5 q9 q10 rfl true true) (Tropic.Step.of_zero _ _ true q17) :);
                              (@Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 q6 q9) (HB.ell_pos (Slot.I s)) q18 :)
                            have q23 := fun (q21 : Tropic.Good q5 false false q10) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 q6 q9) (HB.ell_pos (Slot.I s)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q5 q9 q10 rfl true true) (@Tropic.Step.of_zero q5 q10 _ q21))
                            have q26 := fun (q24 : ¬Tropic.Good q5 true false q10) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 q6 q9) (HB.ell_pos (Slot.I s)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q5 q9 q10 rfl true true) (@Tropic.Step.sign_cover q5 q10 q24))
                            have q27 := Tropic.X.D.good _ _ q3 _ _ _ (Tropic.X.NF.atom q5 q10) (Classical.byContradiction q26)
                            have q28 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q27 q13) q14
                            have q30 := fun (q7 : Tropic.Good q5 true true q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23 (Tropic.Step.sign_zero _ _ q28 q7)
                            have q31 := @Iff.mpr (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 q6 q3) q30
                            exact Classical.byContradiction (fun (q1 : ¬0 < q3) => q1 q31))
                         | (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q3 := 2 / Slot.ell t
                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                            let q6 := Tropic.Step.zero q5
                            let q9 := HB.ell (Slot.I t)
                            let q10 := Tropic.Op.inv q5 q9
                            have q11 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.divRow q5 2 q9) (Tropic.Op.castRow q5 2)
                            have q12 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q5)))
                            have q13 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q12 (@Eq.refl Bool true)
                            have q14 := Tropic.X.NF.scale q5 q10 q3 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps
                              (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q10 (nat_lit 1)
                              (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) 0 2 1 0 (@Eq.refl Bool true) q11 (Tropic.X.NF.atom q5 q10) q13
                            have q16 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                            have q20 := fun (q8 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q10 q3) => have q15 := (Tropic.X.D.small q5 false q10 false q3 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩)
                              (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) q14 q8 :); have q17 := (Tropic.X.D.donePos _ _ _ _
                              (Tropic.X.D.scale _ _ _ _ _ _ _ _ q15 q16) (Tropic.X.NF.atom q5 q10) :); have q18 := (Iff.mp (Tropic.Step.inv_good q5 q9 q10 rfl true true) (Tropic.Step.of_zero _ _ true q17) :);
                              (@Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 q6 q9) (HB.ell_pos (Slot.I t)) q18 :)
                            have q23 := fun (q21 : Tropic.Good q5 false false q10) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 q6 q9) (HB.ell_pos (Slot.I t)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q5 q9 q10 rfl true true) (@Tropic.Step.of_zero q5 q10 _ q21))
                            have q26 := fun (q24 : ¬Tropic.Good q5 true false q10) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 q6 q9) (HB.ell_pos (Slot.I t)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q5 q9 q10 rfl true true) (@Tropic.Step.sign_cover q5 q10 q24))
                            have q27 := Tropic.X.D.good _ _ q3 _ _ _ (Tropic.X.NF.atom q5 q10) (Classical.byContradiction q26)
                            have q28 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q27 q13) q14
                            have q30 := fun (q7 : Tropic.Good q5 true true q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23 (Tropic.Step.sign_zero _ _ q28 q7)
                            have q31 := @Iff.mpr (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 q6 q3) q30
                            exact Classical.byContradiction (fun (q1 : ¬0 < q3) => q1 q31))
                         | (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q5 := HB.ell (Slot.I s)
                            let q7 := Tropic.Step.two q4
                            let q8 := Tropic.Step.one q4
                            have q9 := And.right (And.right (Settings.gaps z.toSettings))
                            have q10 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Params.d z)) z.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                            have q11 := Tropic.Step.cmp_link q4 (Scale.v z.r) z.bar q8 (And.left (And.right q9)) (Tropic.Step.cmp_z _ _ _ _ q10)
                            have q12 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.h) (Scale.v z.G) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (And.right q9)))
                            let q13 := Tropic.Op.inv q4 q5
                            have q14 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => Scale.v z.G) fun h => Tropic.Step.cost q4 (Scale.v z.G))) (Tropic.fork q4 4
                              (Tropic.fork q4 3 (fun h => (2 / Slot.ell s)⁻¹) fun h => q5) (Tropic.fork q4 5 (fun h => q13) fun h => 2 / Slot.ell s)) }) 1 (Scale.v z.G) 11 rfl rfl
                            have q15 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => Scale.v z.G) fun h => Tropic.Step.cost q4 (Scale.v z.G))) (Tropic.fork q4 4
                              (Tropic.fork q4 3 (fun h => (2 / Slot.ell s)⁻¹) fun h => q5) (Tropic.fork q4 5 (fun h => q13) fun h => 2 / Slot.ell s)) }) 2 (Tropic.Step.cost q4 (Scale.v z.G)) 11 rfl rfl
                            let q16 := Tropic.Mag.join q4 q7 (Scale.v z.G)
                            have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q16)
                            have q18 := Tropic.Mag.weak _ _ _ q7 _ _ q14 _ _ q15 (Tropic.Step.cost_lb q4 (Scale.v z.G)) (Tropic.Step.cmp_z _ _ _ _ q12) q17
                            have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) (@Tropic.Mag.rightMark q4 _ q7 _ (@Tropic.Mag.rootMark q4 _))) _ q18
                            have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q8 11 rfl rfl))) _ q19
                            have q21 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => Scale.v z.G) fun h => Tropic.Step.cost q4 (Scale.v z.G))) (Tropic.fork q4 4
                              (Tropic.fork q4 3 (fun h => (2 / Slot.ell s)⁻¹) fun h => q5) (Tropic.fork q4 5 (fun h => q13) fun h => 2 / Slot.ell s)) }) 0 q8 11 rfl rfl
                            have q22 := @Iff.mp _ (¬Tropic.Cmp q4 q7 (Scale.v z.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                            have q23 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => Scale.v z.G) fun h => Tropic.Step.cost q4 (Scale.v z.G))) (Tropic.fork q4 4
                              (Tropic.fork q4 3 (fun h => (2 / Slot.ell s)⁻¹) fun h => q5) (Tropic.fork q4 5 (fun h => q13) fun h => 2 / Slot.ell s)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                            have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q14 q22 q11 _ q20 q23
                            have q29 := fun (q25 : Tropic.Good q4 false false q5) => have q26 := (Iff.mpr (Tropic.Step.inv_good q4 q5 q13 rfl false false) q25 :); have q27 := (Iff.mp (Tropic.Step.inv_good q4 q5 q13 rfl true true)
                              (Tropic.Step.of_zero _ _ true q26) :); (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (HB.ell_pos (Slot.I s)) q27 :)
                            have q30 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => Scale.v z.G) fun h => Tropic.Step.cost q4 (Scale.v z.G))) (Tropic.fork q4 4
                              (Tropic.fork q4 3 (fun h => (2 / Slot.ell s)⁻¹) fun h => q5) (Tropic.fork q4 5 (fun h => q13) fun h => 2 / Slot.ell s)) }) 4 q5 11 rfl rfl
                            have q31 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => Scale.v z.G) fun h => Tropic.Step.cost q4 (Scale.v z.G))) (Tropic.fork q4 4
                              (Tropic.fork q4 3 (fun h => (2 / Slot.ell s)⁻¹) fun h => q5) (Tropic.fork q4 5 (fun h => q13) fun h => 2 / Slot.ell s)) }) 5 q13 11 rfl rfl
                            have q32 := Tropic.Mag.ofInv _ _ _ _ q30 _ _ q31 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13) q29
                            have q34 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.divRow q4 2 q5) (Tropic.Op.castRow q4 2)
                            have q35 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q4)))
                            have q36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q35 (@Eq.refl Bool true)
                            have q37 := Tropic.X.NF.scale q4 q13 (2 / Slot.ell s) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q13 (nat_lit 1)
                              (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q13
                              (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4)))) 0 2 1 0 (@Eq.refl Bool true) q34 (Tropic.X.NF.atom q4 q13) q36
                            have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                            have q43 := fun (q33 : ¬Tropic.Cmp q4 q7 q13 (2 / Slot.ell s)) => have q38 := (Tropic.X.D.small q4 false q13 false (2 / Slot.ell s) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨2, 0, 0⟩)
                              (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4)))) q37 q33 :); have q40 := (Tropic.X.D.donePos _ _ _ _
                              (Tropic.X.D.scale _ _ _ _ _ _ _ _ q38 q39) (Tropic.X.NF.atom q4 q13) :); have q41 := (Iff.mp (Tropic.Step.inv_good q4 q5 q13 rfl true true) (Tropic.Step.of_zero _ _ true q40) :);
                              (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (HB.ell_pos (Slot.I s)) q41 :)
                            have q46 := fun (q44 : Tropic.Good q4 false false q13) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (HB.ell_pos (Slot.I s)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q4 q5 q13 rfl true true) (@Tropic.Step.of_zero q4 q13 _ q44))
                            have q47 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q46
                            have q48 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => Scale.v z.G) fun h => Tropic.Step.cost q4 (Scale.v z.G))) (Tropic.fork q4 4
                              (Tropic.fork q4 3 (fun h => (2 / Slot.ell s)⁻¹) fun h => q5) (Tropic.fork q4 5 (fun h => q13) fun h => 2 / Slot.ell s)) }) 6 (2 / Slot.ell s) 11 rfl rfl
                            have q49 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => Scale.v z.G) fun h => Tropic.Step.cost q4 (Scale.v z.G))) (Tropic.fork q4 4
                              (Tropic.fork q4 3 (fun h => (2 / Slot.ell s)⁻¹) fun h => q5) (Tropic.fork q4 5 (fun h => q13) fun h => 2 / Slot.ell s)) }) 3 ((2 / Slot.ell s)⁻¹) 11 rfl rfl
                            have q50 := @Eq.refl (NSA.Obj.El (fixed ℝ)) ((2 / Slot.ell s)⁻¹)
                            have q51 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q48 _ _ q49 q50 q47)
                            have q52 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q32) _ (Tropic.Mag.ofUnit _ _ q16 _ q51)
                            have q58 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q61 := fun (q59 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q8 q5)) => @Iff.mp (q5 < 1) _ (Tropic.Op.ltNot q4 q5 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q8 q5)
                              (@Tropic.Step.sign_cover q4 _ q59))
                            have q62 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q63 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q4)))
                            have q64 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q62 q63
                            have q65 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q8 q5) (Tropic.X.NF.one q4) (Tropic.X.NF.atom q4 q5) q64
                            have q66 := Tropic.X.D.good _ _ q5 _ _ _ q65 (Classical.byContradiction q61)
                            have q67 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q68 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                              (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q4))))
                            have q69 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q67 q68
                            have q73 := fun (q1 : ¬Scale.Mod z.G (2 / Slot.ell s)⁻¹) => have q56 := (fun (q6 : Tropic.Cmp q4 q7 q5 q8) => have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q4 _ q16 _
                              (@Tropic.Mag.weak q4 _ q16 q7 q13 _ q31 _ _ q48 (Classical.byContradiction q43) q46 q17) _ (@Tropic.Mag.weak q4 _ q16 q7 q5 _ q30 q8 _ q21 q6 q29 q17)) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _
                              (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) q1 q11 _ q53 (@Tropic.checked q4 _ _ 11 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q54) :) :);
                              have q57 := (Tropic.X.D.small _ true _ true q8 _ (Tropic.X.NF.one q4) q56 :); have q70 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q57 q58) q66 q69 :);
                              have q71 := (Tropic.X.D.doneNeg _ _ _ _ _ q70 (Tropic.X.NF.atom q4 q5) q62 :); (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (HB.ell_pos (Slot.I s)) q71 :)
                            exact Classical.byContradiction q73)
                         | (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 _ qi2 _ _
                            let q2 := fixed ℝ
                            let q3 := z.toSettings
                            let q4 := Scale.v q3.G
                            have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q6 := 2 / Slot.ell s
                            let q7 := 2 / Slot.ell t
                            have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q9 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                            let q10 := Tropic.Step.zero q9
                            let q11 := slotCap z
                            have q13 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                            let q14 := Scale.v (Params.d z)
                            let q15 := Tropic.Step.one q9
                            have q16 := @Iff.mp _ (¬Tropic.Cmp q9 q14 q3.bar q15) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                            let q17 := Scale.v q3.r
                            have q18 := Tropic.Step.cmp_link q9 q17 q3.bar q15 (And.left q13) (Tropic.Step.cmp_z _ _ _ _ q16)
                            let q19 := Scale.v q3.h
                            have q20 := @Iff.mp _ (¬Tropic.Cmp q9 q19 q4 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q13))
                            let q21 := Tropic.Step.two q9
                            let q22 := floorWide z
                            let q23 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q21 q19) q17) q11) q22) q14) q4
                            have q24 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q23)
                            have q25 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q24)
                            have q26 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q25)
                            let q27 := HB.ell (Slot.I s)
                            let q28 := Tropic.Op.inv q9 q27
                            let q29 := q6 - q7
                            let q30 := HB.ell (Slot.I t)
                            let q31 := Tropic.Op.inv q9 q30
                            let q32 := Tropic.Op.mul q9 q31 q28
                            let q33 := Tropic.Op.mul q9 (Slot.ell s - Slot.ell t) q32
                            let q34 : (Tropic.Basis q9) := { base := 41, env := Tropic.fork q9 9 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q4) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q4)
                                                               (Tropic.fork q9 3 (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => q22) fun h => Tropic.Step.cost q9 q22) (Tropic.fork q9 7
                                                               (fun h => q14) (Tropic.fork q9 8 (fun h => Tropic.Step.cost q9 q14) fun h => q3.bar)))) (Tropic.fork q9 14 (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h =>
                              Slot.ell s - Slot.ell t) fun h => q27) (Tropic.fork q9 12 (fun h => q28) (Tropic.fork q9 13 (fun h => q29) fun h => Slot.t s))) (Tropic.fork q9 17 (Tropic.fork q9 15 (fun h => Slot.t s * Slot.ell s)
                              (Tropic.fork q9 16 (fun h => Tropic.Step.cost q9 q11) fun h => q11)) (Tropic.fork q9 18 (fun h => q31) (Tropic.fork q9 19 (fun h => q32) fun h => q33)))) }
                            have q35 := Tropic.spot_intro q9 q34 2 (Tropic.Step.cost q9 q4) 41 rfl rfl
                            have q36 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q9 q34 1 q4 41 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q9 q4) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.leftMark _ _ _ _ q26)
                            have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ _ q4 _ (@Tropic.spot_intro q9 _ 2 _ 41 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q4 (@Tropic.Mag.rootMark q9 _))) _ q36
                            have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 0 q15 41 rfl rfl))) _ q37
                            have q39 := @Iff.mp _ (¬Tropic.Cmp q9 q21 q4 q15) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                            have q40 := Tropic.checked q9 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0))
                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1))))))) 41 rfl rfl
                            have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q34 0 q15 41 rfl rfl) _ _ (Tropic.spot_intro q9 q34 1 q4 41 rfl rfl) q39 q18 _ q38 q40
                            have q42 := Tropic.Mag.joinOut _ _ _ _ q41 (@Tropic.Mag.forceOut q9 q34 q23 q19 q15 _ (Tropic.spot_intro q9 q34 0 q15 41 rfl rfl) q4 _ (Tropic.spot_intro q9 q34 1 q4 41 rfl rfl) q20 q18 _ q38 q40)
                            have q43 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q34 0 q15 41 rfl rfl)
                            have q44 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q34 4 _ 41 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q26)
                            have q45 := @Iff.mp _ (¬Tropic.Cmp q9 q17 q19 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q13))
                            have q46 := Tropic.spot_intro q9 q34 4 (Tropic.Step.cost q9 q19) 41 rfl rfl
                            have q47 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q9 q34 3 q19 41 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q9 q19) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.leftMark _ _ _ _ q26)
                            have q48 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q43) _ (Tropic.Mag.plus _ _ _ _ q44 _ q47)
                            have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q34 0 q15 41 rfl rfl) _ _ (Tropic.spot_intro q9 q34 3 q19 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q13))) q18 _ q48
                              (@Tropic.checked q9 q34 _ 41 rfl rfl)
                            have q50 := @Iff.mp _ (¬Tropic.Cmp q9 q11 q22 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                            have q51 := Tropic.spot_intro q9 q34 6 (Tropic.Step.cost q9 q22) 41 rfl rfl
                            have q52 := Tropic.Mag.marked _ _ _ _ _ q51 (@Tropic.Mag.rightMark q9 q23 _ q22 (Tropic.Mag.leftMark _ _ _ _ q24))
                            let q53 := Scale.v q3.u
                            have q54 := @Iff.mp _ (¬Tropic.Cmp q9 q53 q22 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                            have q55 := Tropic.Mag.weak q9 q34 q23 q21 q22 (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.spot_intro q9 q34 5 q22 41 rfl rfl) (Tropic.Step.cost q9 q22) (Tropic.Pack.spot (Nat.pow 41 6)) q51
                              (Tropic.Step.cost_lb q9 q22) (Tropic.Step.cmp_z _ _ _ _ q54) (Tropic.Mag.leftMark _ _ _ _ q26)
                            have q56 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q43) _ (Tropic.Mag.plus _ _ _ _ q52 _ q55)
                            have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q34 0 q15 41 rfl rfl) _ _ (Tropic.spot_intro q9 q34 5 q22 41 rfl rfl) q50 q18 _ q56 (@Tropic.checked q9 q34 _ 41 rfl rfl)
                            have q58 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q42 q49) q57
                            have q59 := @Iff.mp _ (¬Tropic.Cmp q9 q22 q14 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                            have q60 := Tropic.spot_intro q9 q34 8 (Tropic.Step.cost q9 q14) 41 rfl rfl
                            have q61 := Tropic.Mag.marked _ _ _ _ _ q60 (@Tropic.Mag.rightMark q9 q23 _ q14 q24)
                            have q62 := @Iff.mp _ (¬Tropic.Cmp q9 q53 q14 q15) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                            have q63 := Tropic.Mag.weak q9 q34 q23 q21 q14 (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.spot_intro q9 q34 7 q14 41 rfl rfl) (Tropic.Step.cost q9 q14) (Tropic.Pack.spot (Nat.pow 41 8)) q60
                              (Tropic.Step.cost_lb q9 q14) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.leftMark _ _ _ _ q26)
                            have q64 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q43) _ (Tropic.Mag.plus _ _ _ _ q61 _ q63)
                            have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q34 0 q15 41 rfl rfl) _ _ (Tropic.spot_intro q9 q34 7 q14 41 rfl rfl) q59 q18 _ q64 (@Tropic.checked q9 q34 _ 41 rfl rfl)
                            have q66 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q58 q65) (@Tropic.Mag.forceOut q9 q34 q23 q14 q15 _ (Tropic.spot_intro q9 q34 0 q15 41 rfl rfl) _ _
                              (@Tropic.spot_intro q9 q34 9 _ 41 rfl rfl) q16 q18 _ (@Tropic.Mag.weak q9 q34 q23 q17 _ _ (@Tropic.spot_intro q9 q34 9 _ 41 rfl rfl) q15 _ (Tropic.spot_intro q9 q34 0 q15 41 rfl rfl) (And.left q13)
                              (Tropic.Step.cmp_z _ _ _ _ q16) (@Tropic.Mag.rightMark q9 q23 _ q17 (Tropic.Mag.leftMark _ _ _ _ q25))) (@Tropic.checked q9 q34 _ 41 rfl rfl))
                            have q67 := Tropic.spot_intro q9 q34 10 (Slot.ell s - Slot.ell t) 41 rfl rfl
                            let q72 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q31 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
                            have q73 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q72
                            have q74 := @Cash.Proof.preR _ (Tropic.X.NF.setup q9) q28 _ _ _ 1 q73
                            have q75 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 (@Eq.refl Bool true)
                            have q76 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q32) (Tropic.X.NF.atom q9 q31) (Tropic.X.NF.atom q9 q28) q75
                            have q77 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q72
                            have q78 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q30 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q72 q72 1 q77
                            let q79 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q30 (nat_lit 1) q72
                            have q80 := @Cash.Proof.preR (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q28 (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q30 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
                              (Tropic.X.NF.setup q9))) q72 q79 1 q78
                            have q81 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q80 (@Eq.refl Bool true)
                            let q82 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q28 (nat_lit 1) q72
                            have q83 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q82
                            have q84 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q27 _ _ _ 1 q83
                            have q85 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 (@Eq.refl Bool true)
                            let q86 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q27 (nat_lit 1) q82
                            let q87 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q86
                            let q88 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q28 (nat_lit 1) q79
                            let q89 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q88
                            have q90 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q87 q89
                            have q91 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q85 q81 q90
                            have q92 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q30 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩)
                              (⟨1, 0, 0⟩) rfl
                            have q93 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q27 (nat_lit 1)
                              (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))))
                            have q94 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q92 q93
                            have q95 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q27 q30) (Tropic.X.NF.atom q9 q27) (Tropic.X.NF.atom q9 q30) q94
                            have q96 := Tropic.X.NF.mul _ (Slot.ell s - Slot.ell t) _ q33 _ _ _ (@Eq.refl (NSA.Obj.El q2) q33) q95 q76 q91
                            have q97 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q88
                            have q98 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q97 (@Eq.refl Bool true)
                            have q99 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q86
                            have q100 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q99 (@Eq.refl Bool true)
                            have q101 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) q88) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9)
                              (⟨0, 2, 0⟩) q86)
                            have q102 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q98 q100 q101
                            let q104 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q28 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
                            have q105 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q104
                            have q106 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q105 (@Eq.refl Bool true)
                            have q107 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q79
                            have q108 := @Cash.Proof.preR (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q28 q79 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q79 1 q107
                            have q109 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q108 (@Eq.refl Bool true)
                            let q110 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q104
                            let q111 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q88
                            have q112 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q110 q111
                            have q113 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q106 q109 q112
                            let q114 := Tropic.Op.mul q9 q30 q31
                            let q115 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q104
                            let q116 := Tropic.Op.mul q9 (Tropic.Op.sub q9 q114 q15) q115
                            have q117 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
                            have q118 := Tropic.X.NF.mul _ q30 _ q114 _ _ _ (@Eq.refl (NSA.Obj.El q2) q114) (Tropic.X.NF.atom q9 q30) (Tropic.X.NF.atom q9 q31) q117
                            have q119 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q120 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q79)
                            have q121 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q119 q120
                            have q122 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q114 q15) q118 (Tropic.X.NF.one q9) q121
                            have q123 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q116) q122 (@Eq.refl (NSA.Obj.El q2) q115) q113
                            have q128 := fun (q124 : Tropic.Good q9 false false q30) => have q125 := (Iff.mpr (Tropic.Step.inv_good q9 q30 q31 rfl false false) q124 :); have q126 := (Iff.mp (Tropic.Step.inv_good q9 q30 q31 rfl true true)
                              (Tropic.Step.of_zero _ _ true q125) :); (@Iff.mp (0 < q30) (¬Tropic.Good q9 true true q30) (Tropic.Op.ltNot q9 q10 q30) (HB.ell_pos (Slot.I t)) q126 :)
                            have q129 := Tropic.X.D.good _ false q29 true _ _ q123 (Tropic.X.clearEq _ _ q31 q115 rfl q128)
                            have q130 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q97 rfl
                            have q131 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q105 rfl
                            let q132 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 2, 0⟩) q88
                            let q133 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) q104
                            have q134 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q132 q133
                            have q135 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q130 q131 q134
                            let q136 := Tropic.Op.mul q9 q27 q28
                            have q137 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q27 _ _ _ 1 q105
                            have q138 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q137 (@Eq.refl Bool true)
                            have q139 := Tropic.X.NF.mul _ q27 _ q136 _ _ _ (@Eq.refl (NSA.Obj.El q2) q136) (Tropic.X.NF.atom q9 q27) (Tropic.X.NF.atom q9 q28) q138
                            have q140 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q27
                              (nat_lit 1) q104))
                            have q141 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q119 q140
                            have q142 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q136 q15) q139 (Tropic.X.NF.one q9) q141
                            have q143 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q77 rfl
                            have q144 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q28 _ _ _ 1 q77
                            have q145 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q27 q104 q72 q82 1 q144
                            have q146 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 (@Eq.refl Bool true)
                            let q147 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q72
                            have q148 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q147 q87
                            have q149 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q143 q146 q148
                            have q154 := fun (q150 : Tropic.Good q9 false false q27) => have q151 := (Iff.mpr (Tropic.Step.inv_good q9 q27 q28 rfl false false) q150 :); have q152 := (Iff.mp (Tropic.Step.inv_good q9 q27 q28 rfl true true)
                              (Tropic.Step.of_zero _ _ true q151) :); (@Iff.mp (0 < q27) (¬Tropic.Good q9 true true q27) (Tropic.Op.ltNot q9 q10 q27) (HB.ell_pos (Slot.I s)) q152 :)
                            let q155 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q72
                            have q156 := Tropic.X.D.good _ _ q29 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q142 rfl q149) (Tropic.X.clearEq _ _ q28 q155 rfl q154)
                            have q157 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q77 rfl
                            have q158 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q99 rfl
                            let q159 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 2, 0⟩) q72
                            let q160 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) q86
                            have q161 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q159 q160
                            have q162 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q157 q158 q161
                            have q163 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q132 q159
                            have q164 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q133 q160
                            have q165 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q132 q159) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q160 q133)
                            have q166 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q163 q164 q165
                            have q167 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q129 q135) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q156 q162) q166
                            have q168 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q159 q133
                            have q169 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q88 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                            have q170 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q159
                            have q171 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q132 q159 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) q88) (@Cash.Proof.z (NSA.Obj.El q2)
                              (Tropic.X.NF.setup q9)) q159 q169 q170
                            have q172 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q86 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q173 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q133
                            have q174 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q160 q133 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 2, 0⟩) q86) (@Cash.Proof.z (NSA.Obj.El q2)
                              (Tropic.X.NF.setup q9)) q133 q172 q173
                            have q175 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q171 q174 q168
                            have q176 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.divRow q9 2 q27) (Tropic.Op.castRow q9 2)
                            have q177 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q105 rfl
                            have q178 := Tropic.X.NF.scale q9 q28 q6 q115 q133 0 2 1 0 (@Eq.refl Bool true) q176 (Tropic.X.NF.atom q9 q28) q177
                            have q179 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.divRow q9 2 q30) (Tropic.Op.castRow q9 2)
                            have q180 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q77 rfl
                            have q181 := Tropic.X.NF.scale q9 q31 q7 q155 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) q72) 0 2 1 0 (@Eq.refl Bool true) q179 (Tropic.X.NF.atom q9 q31) q180
                            have q182 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q72 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q183 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q159 q133 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) q72) (@Cash.Proof.z (NSA.Obj.El q2)
                              (Tropic.X.NF.setup q9)) q133 q182 q173
                            have q184 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q6 q7) q178 q181 q183
                            have q192 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q34 11 q27 41 rfl rfl) _ _ (Tropic.spot_intro q9 q34 12 q28 41 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q28) q154
                            have q193 := Tropic.Mag.negUnit q9 q34 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot (Nat.pow 41 12))) q192
                            have q194 := Tropic.Mag.ofUnit q9 q34 q23 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot (Nat.pow 41 12)))) q193
                            have q195 := Tropic.spot_intro q9 q34 14 (Slot.t s) 41 rfl rfl
                            have q196 := Tropic.spot_intro q9 q34 15 (Slot.t s * Slot.ell s) 41 rfl rfl
                            have q199 := fun (q197 : Tropic.Good q9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q10 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q9
                              (Slot.t s) true q197)
                            have q200 := Tropic.Step.prod_nz q9 (Slot.t s) q27 (Slot.t s * Slot.ell s) rfl q199 q154
                            have q201 := Tropic.Mag.ofMul _ _ _ _ q195 _ _ (Tropic.spot_intro q9 q34 11 q27 41 rfl rfl) _ _ q196 rfl q200
                            have q202 := Tropic.Mag.plus _ _ _ _ q194 _ (Tropic.Mag.ofUnit _ _ q23 _ q201)
                            have q203 := Tropic.Mag.plus _ _ _ _ q202 _ (@Tropic.Mag.plus q9 q34 q23 _ (@Tropic.Mag.weak q9 q34 q23 q4 q15 _ (Tropic.spot_intro q9 q34 0 q15 41 rfl rfl) _ _ q196 qi2 q18 (@Tropic.Mag.rightMark q9 q23 _ q4
                              (Tropic.Mag.rootMark q9 q23))) _ (@Tropic.Mag.marked q9 q34 q23 q11 _ (@Tropic.spot_intro q9 q34 16 _ 41 rfl rfl) (@Tropic.Mag.rightMark q9 q23 _ q11 q25)))
                            have q204 := Tropic.spot_intro q9 q34 16 (Tropic.Step.cost q9 q11) 41 rfl rfl
                            have q205 := @Iff.mp _ (¬Tropic.Cmp q9 q53 q11 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                            have q206 := Tropic.Mag.weak q9 q34 q23 q21 q11 (Tropic.Pack.spot (Nat.pow 41 17)) (Tropic.spot_intro q9 q34 17 q11 41 rfl rfl) (Tropic.Step.cost q9 q11) (Tropic.Pack.spot (Nat.pow 41 16)) q204
                              (Tropic.Step.cost_lb q9 q11) (Tropic.Step.cmp_z _ _ _ _ q205) (Tropic.Mag.leftMark _ _ _ _ q26)
                            have q209 := fun (q207 : Tropic.Good q9 false false q31) => @Iff.mp (0 < q30) (¬Tropic.Good q9 true true q30) (Tropic.Op.ltNot q9 q10 q30) (HB.ell_pos (Slot.I t)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q9 q30 q31 rfl true true) (@Tropic.Step.of_zero q9 q31 _ q207))
                            have q212 := fun (q210 : Tropic.Good q9 false false q28) => @Iff.mp (0 < q27) (¬Tropic.Good q9 true true q27) (Tropic.Op.ltNot q9 q10 q27) (HB.ell_pos (Slot.I s)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q9 q27 q28 rfl true true) (@Tropic.Step.of_zero q9 q28 _ q210))
                            have q213 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q34 18 q31 41 rfl rfl) _ _ (Tropic.spot_intro q9 q34 12 q28 41 rfl rfl) _ _ (Tropic.spot_intro q9 q34 19 q32 41 rfl rfl) rfl
                              (Tropic.Step.prod_nz _ _ _ _ rfl q209 q212)
                            have q214 := Tropic.Mag.plus _ _ _ _ q206 _ (Tropic.Mag.ofUnit _ _ q23 _ q213)
                            have q217 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q43) 2
                            have q219 := Tropic.Mag.marked _ _ _ _ _ q204 (@Tropic.Mag.rightMark q9 q23 _ q11 q25)
                            have q220 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q34 q23 _ (@Tropic.Mag.weak q9 q34 q23 q4 q15 _ (Tropic.spot_intro q9 q34 0 q15 41 rfl rfl) _ _ q196 qi2 q18 (@Tropic.Mag.rightMark q9 q23 _ q4
                              (Tropic.Mag.rootMark q9 q23))) 2) _ (Tropic.Mag.times _ _ _ _ q219 2)
                            have q221 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q34 q23 _ (Tropic.Mag.ofUnit _ _ q23 _ q201) 2) _ q220
                            have q233 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q235 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q88 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q236 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q237 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
                            let q238 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q86
                            have q239 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q89 q87 q111 q238 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (@Cash.Proof.z
                              (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q235 q236 q237
                            have q241 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q110 q238
                            have q242 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q111 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q238 q110)
                            have q243 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q241 q242
                            have q244 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q245 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q246 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q111 q110 q89 q115 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (@Cash.Proof.z
                              (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q244 q245 q237
                            have q247 := Tropic.Step.of_zero _ q116 true (Tropic.X.clearEq _ _ q31 q115 rfl q128)
                            have q248 := Tropic.X.D.good q9 true q31 true q116 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q111 q110) q123 q247
                            have q249 := Tropic.Step.of_zero _ (Tropic.Op.mul q9 (Tropic.Op.sub q9 q136 q15) q155) false (Tropic.X.clearEq _ _ q28 q155 rfl q154)
                            have q250 := Tropic.X.D.good _ _ q31 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q142 rfl q149) q249
                            have q251 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q89 q147
                            have q252 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q115 q87
                            have q253 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q89 q147) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q87 q115)
                            have q254 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q251 q252 q253
                            have q255 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q248 q246) q250 q254
                            have q256 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q147
                            have q257 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q89 q147 q111 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q147 q244 q256
                            have q258 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q259 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q238 q110 q87 q115 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) (@Cash.Proof.z
                              (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q258 q245 q237
                            have q260 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q147
                            have q261 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q111 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q238 q110) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q89 q147)
                              (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q87 q115) q147 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q9)) q147 q257 q259 q260
                            have q263 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            let q276 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
                            have q278 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q276 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q279 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q276 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            let q280 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (Slot.t s) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q9))
                            have q281 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q280)
                            have q282 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q279 q281
                            have q283 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 (Slot.t s) q11) (Tropic.X.NF.atom q9 (Slot.t s)) (Tropic.X.NF.atom q9 q11) q282
                            have q284 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t s) q11)) (Tropic.Op.leSub q9 (Slot.t s) q11) (And.right (@And.right _ _ qi1))
                            have q285 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q280 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q286 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q279 q285 q237
                            have q287 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ (Slot.t s) _ _ _ q283 q284) q286
                            have q288 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q280)
                            have q289 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q279 q288
                            have q291 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) q280 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q294 := fun (q1 : ¬AlmostEq q4 q6 q7) => have q71 := (fun (q70 : ¬Tropic.Cmp q9 q4 q15 q29) => q1 (@Iff.mpr _ _ (@Iff.refl _) q70) :); have q187 := (fun (q69 : ¬Tropic.Cmp q9 q21 q29 q33) =>
                              have q103 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q96 q69) q102 :); have q185 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q103 q167 q175) q184 :);
                              (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q18 q185 :) :); have q188 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q18 :); have q191 := (fun
                              (q68 : Tropic.Good q9 false false (Slot.ell s - Slot.ell t)) => have q189 := (Tropic.Step.prod_left q9 (Slot.ell s - Slot.ell t) q32 q33 rfl q68 :); (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q187) q188 q189 :) :); have q218 := (Tropic.Mag.plus _ _ _ _ q217 _ (@Tropic.Mag.plus q9 q34 q23 _ (@Tropic.Mag.times q9 q34 q23 _ q194 2) _ (@Tropic.Mag.weak q9 q34 q23 q4 q15 _
                              (Tropic.spot_intro q9 q34 0 q15 41 rfl rfl) q29 _ (@Tropic.spot_intro q9 q34 13 q29 41 rfl rfl) (Classical.byContradiction q71) q18 (@Tropic.Mag.rightMark q9 q23 _ q4 (Tropic.Mag.rootMark q9 q23)))) :);
                              have q222 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q213) _ (@Tropic.Mag.ofUnit q9 q34 q23 _ (@Tropic.Mag.ofMul q9 q34 _ _ q67 q32 _ (Tropic.spot_intro q9 q34 19 q32 41 rfl rfl) q33 _
                              (Tropic.spot_intro q9 q34 20 q33 41 rfl rfl) (@Eq.refl (NSA.Obj.El q2) q33) (@Tropic.Step.cmp_link q9 q21 q29 q33 (Classical.byContradiction q187) q188))) :); have q223 := (Tropic.Mag.plus _ _ _ _
                              (@Tropic.Mag.times q9 q34 q23 _ q206 2) _ q222 :); have q224 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q34 13 q29 41 rfl rfl) _ _ (Tropic.spot_intro q9 q34 20 q33 41 rfl rfl)
                              (Classical.byContradiction q187) q188 (Tropic.Mag.leftMark _ _ _ _ q26) :); have q275 := (fun (q12 : Tropic.Promo q9 true (Slot.t s) q11) => have q231 := (fun (q216 : Tropic.Cmp q9 q21 q31 q28) =>
                              have q225 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q34 18 q31 41 rfl rfl) _ _ (Tropic.spot_intro q9 q34 12 q28 41 rfl rfl) q216 q209 (Tropic.Mag.leftMark _ _ _ _ q26) :);
                              have q226 := (Tropic.Mag.plus _ _ _ _ q225 _ (@Tropic.Mag.times q9 q34 q23 _ (@Tropic.Mag.weak q9 q34 q23 q21 _ _ q195 q11 _ (Tropic.spot_intro q9 q34 17 q11 41 rfl rfl)
                              (@Tropic.Step.promo_cmp q9 _ q11 _ q12) q199 (Tropic.Mag.leftMark _ _ _ _ q26)) 2) :); have q227 := (Tropic.Mag.plus _ _ _ _ q223 _ (Tropic.Mag.plus _ _ _ _ q224 _ q226) :);
                              have q228 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q218 _ q221) _ q227 :); have q229 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q9 q34 0 q15 41 rfl rfl) (@Iff.mp _ _
                              (@Iff.refl _) e) q191 _ q228 (@Tropic.checked q9 q34 _ 41 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q229) :) :); have q232 := (Tropic.X.D.small _ true _ true _ _
                              (Tropic.X.NF.atom q9 q28) q231 :); have q234 := (Tropic.X.D.negate q9 true q31 q115 q110 q232 q233 :); have q267 := (fun (q215 : ¬Tropic.Promo q9 true q31 q33) => have q240 := (Tropic.X.D.negate _ _ _ _ _
                              (Tropic.X.D.lack _ _ _ _ _ q96 q215) q239 :); have q262 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q234 q240 q243) q255 q261 :); have q264 := (Tropic.X.D.doneNeg q9 true q31 q147 q155 q262
                              (Tropic.X.NF.atom q9 q31) q263 :); have q265 := (Iff.mp (Tropic.Step.inv_good q9 q30 q31 rfl true true) q264 :); (@Iff.mp (0 < q30) (¬Tropic.Good q9 true true q30) (Tropic.Op.ltNot q9 q10 q30) (HB.ell_pos
                              (Slot.I t)) q265 :) :); have q268 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q267) :); have q269 := (Tropic.Mag.weak q9 q34 q23 q21 q31 (Tropic.Pack.spot (Nat.pow 41 18))
                              (Tropic.spot_intro q9 q34 18 q31 41 rfl rfl) q33 (Tropic.Pack.spot (Nat.pow 41 20)) (Tropic.spot_intro q9 q34 20 q33 41 rfl rfl) q268 q209 (Tropic.Mag.leftMark _ _ _ _ q26) :);
                              have q270 := (Tropic.Mag.weak _ _ _ q21 _ _ q195 _ _ (Tropic.spot_intro q9 q34 17 q11 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q12) q199 (Tropic.Mag.leftMark _ _ _ _ q26) :);
                              have q271 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q34 q23 _ (@Tropic.Mag.ofMul q9 q34 _ _ q67 q32 _ (Tropic.spot_intro q9 q34 19 q32 41 rfl rfl) q33 _ (@Tropic.spot_intro q9 q34 20 q33 41 (@Eq.refl
                              (NSA.Obj.El q2) q33) rfl) (@Eq.refl (NSA.Obj.El q2) q33) (@Tropic.Step.cmp_link q9 q21 q29 q33 (Classical.byContradiction q187) q188))) _ (Tropic.Mag.plus _ _ _ _ q269 _ q270) :);
                              have q272 := (Tropic.Mag.plus _ _ _ _ q203 _ (Tropic.Mag.plus _ _ _ _ q214 _ q271) :); have q273 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _ (Tropic.spot_intro q9 q34 0 q15 41 rfl rfl) (@Iff.mp _ _
                              (@Iff.refl _) e) q191 _ q272 (@Tropic.checked q9 q34 _ 41 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q273) :) :); have q277 := (Tropic.X.D.lack q9 (Slot.t s) true q11
                              (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q276) (Tropic.X.NF.atom q9 q11) q275 :); have q290 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q277 q278) q287 q289 :);
                              have q292 := (Tropic.X.D.doneNeg _ _ _ _ _ q290 (Tropic.X.NF.atom q9 (Slot.t s)) q291 :);
                              (@Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q10 (Slot.t s)) (Slot.t_pos s) q292 :)
                            exact Classical.byContradiction q294))
  have mod_s : z.G.Mod (hlog (2/s.ell)) := by
    have b := s.self_bounds
    unfold Slot.self at b
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ qi2 _ _
     let q2 := z.toSettings
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := HB.a (Slot.I s)
     have q7 := Tropic.Op.scaleMul q5 2 q6 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q5 2)
     let q8 := Slot.mu s / Slot.b s
     let q9 := Slot.t s * Slot.nu s
     let q10 := q9 * hlog (2 / Slot.ell s)
     let q11 := Tropic.Op.sub q5 (q9 / 2) q10
     let q12 := Slot.t s * 2
     let q13 := Tropic.Step.one q5
     let q14 := Slot.t s * Slot.ell s
     let q15 := HB.b (Slot.I s)
     let q16 := Tropic.Op.inv q5 q15
     let q17 := Tropic.Op.sub q5 q15 q6
     let q18 : (Tropic.Basis q5) := { base := 39, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q8 (Slot.nu s)) fun h => Slot.nu s) (Tropic.fork q5 2 (fun h =>
                                        q8) fun h => q9 / 2)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q9) fun h => q11) (Tropic.fork q5 6 (fun h => q10) fun h => Tropic.Op.sub q5 q10 (Slot.t s * (q12 / Slot.a s))))) (Tropic.fork q5 11
                                        (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Slot.t s * (q12 / Slot.a s)) fun h => q13) (Tropic.fork q5 10 (fun h => hlog (2 / Slot.ell s)) fun h => q6)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                        (fun h => (Slot.a s)⁻¹) fun h => q14) (Tropic.fork q5 14 (fun h => Slot.t s) (Tropic.fork q5 15 (fun h => q12) fun h => q12 / Slot.a s))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18
       (Tropic.fork q5 17 (fun h => q15) fun h => q16) (Tropic.fork q5 19 (fun h => Tropic.Step.cost q5 (slotCap z)) fun h => slotCap z)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => floorWide z) fun h => Tropic.Step.cost q5
       (floorWide z)) (Tropic.fork q5 23 (fun h => Scale.v (Params.d z)) fun h => Tropic.Step.cost q5 (Scale.v (Params.d z))))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q2.bar) fun h => Scale.v q2.h)
       (Tropic.fork q5 27 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q2.G)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => Tropic.Op.sub q5 (Slot.t s) (slotCap z))
       (Tropic.fork q5 31 (fun h => 2 * Slot.a s) (Tropic.fork q5 32 (fun h => Tropic.Op.sub q5 q15 (2 * Slot.a s)) fun h => q17))))) }
     have q19 := Tropic.spot_intro q5 q18 31 (2 * Slot.a s) 39 rfl rfl
     have q20 := Tropic.Lin.rscale _ _ _ _ q19 _ _ (Tropic.spot_intro q5 q18 11 q6 39 rfl rfl) _ _ q7
     have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 32 _ 39 rfl rfl) _ _ q19 q15 _ (@Tropic.spot_intro q5 q18 17 q15 39 rfl rfl) (@Tropic.Op.subRow q5 q15 _))
     let q23 := Tropic.Step.two q5
     have q24 := Tropic.spot_intro q5 q18 10 (hlog (2 / Slot.ell s)) 39 rfl rfl
     have q25 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q26 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Params.d z)) q2.bar q13) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
     have q27 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q2.bar q13 (And.left q25) (Tropic.Step.cmp_z _ _ _ _ q26)
     have q28 := Tropic.spot_intro q5 q18 12 ((Slot.a s)⁻¹) 39 rfl rfl
     let q30 := Tropic.Step.zero q5
     have q31 := Tropic.Step.inv_good q5 q6 ((Slot.a s)⁻¹) rfl true true
     have q32 := Tropic.Step.inv_good q5 q6 ((Slot.a s)⁻¹) rfl false false
     have q35 := fun (q29 : Tropic.Good q5 false false q6) => have q33 := (Tropic.Step.of_zero q5 ((Slot.a s)⁻¹) true (Iff.mpr q32 q29) :);
       (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q30 q6) (HB.a_pos (Slot.I s)) (Iff.mp q31 q33) :)
     have q36 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q18 11 q6 39 rfl rfl) _ _ q28 rfl q35
     let q37 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.G) (slotCap z)) (floorWide z)) (Scale.v (Params.d z))) (Scale.v q2.r)) (Scale.v q2.h)
     have q38 := Tropic.Mag.ofUnit _ _ q37 _ (Tropic.Mag.negUnit _ _ _ q36)
     have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q18 _ _ (@Tropic.Mag.ofUnit q5 q18 _ _ (@Tropic.Mag.ofOne q5 q18 _ (Tropic.spot_intro q5 q18 9 q13 39 rfl rfl))) 2) _ q38
     have q40 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q37 _ _ (@Tropic.Mag.leftMark q5 q37 _ _ (@Tropic.Mag.rootMark q5 q37)))
     have q41 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q40)
     have q42 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 9 q13 39 rfl rfl) _ _ (Tropic.spot_intro q5 q18 13 q14 39 rfl rfl) qi2 q27 q41
     have q43 := Tropic.spot_intro q5 q18 14 (Slot.t s) 39 rfl rfl
     have q44 := Tropic.spot_intro q5 q18 1 (Slot.nu s) 39 rfl rfl
     have q47 := fun (q45 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q30 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q5 (Slot.t s) true q45)
     have q49 := Tropic.spot_intro q5 q18 0 (Tropic.Op.sub q5 q8 (Slot.nu s)) 39 rfl rfl
     have q50 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q8 (Slot.nu s))) (Tropic.Op.leSub q5 q8 (Slot.nu s)) (And.left (Slot.nu_bounds s))
     let q55 := HB.ell (Slot.I s)
     have q57 := fun (q54 : Tropic.Good q5 false false q55) => @Iff.mp (0 < q55) (¬Tropic.Good q5 true true q55) (Tropic.Op.ltNot q5 q30 q55) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q5 q55 true q54)
     have q58 := Tropic.Step.prod_nz q5 (Slot.t s) q55 q14 rfl q47 q57
     have q61 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 q17 _ (Tropic.spot_intro q5 q18 33 q17 39 rfl rfl) q6 _ (Tropic.spot_intro q5 q18 11 q6 39 rfl rfl) q15 _
       (@Tropic.spot_intro q5 q18 17 q15 39 rfl rfl) (@Tropic.Op.subRow q5 q15 q6))) 2
     have q62 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q61 _ q21)
     have q64 := Tropic.spot_intro q5 q18 32 (Tropic.Op.sub q5 q15 (2 * Slot.a s)) 39 rfl rfl
     have q65 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q15 (2 * Slot.a s))) (Tropic.Op.leSub q5 q15 (2 * Slot.a s)) (b_le s)
     have q69 := fun (q67 : Tropic.Good q5 true true q17) => Iff.mp (Tropic.Op.ltNot q5 q6 q15) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q15 q6) q67)
     have q71 := fun (q60 : ¬Tropic.Promo q5 true q17 q15) => have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 17 q15 39 rfl rfl) q60 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 17))) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 32))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q64 q65) :);
       (Tropic.Lin.finish q5 q18 true q17 true (Tropic.Pack.spot (Nat.pow 39 33)) (Tropic.spot_intro q5 q18 33 q17 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 39 33)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 39 31)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 11)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 32)) (Tropic.Pack.spot (Nat.pow 39 31))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 39 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 32))))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q66) 1
          (@Tropic.checked q5 q18 _ 39 rfl rfl) q69 :)
     have q72 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71)
     have q76 := fun (q73 : Tropic.Good q5 false false q17) => have q74 := (@Iff.mpr _ (Tropic.Good q5 true true q17) (Tropic.Op.leSub q5 q15 q6) (Tropic.Step.of_zero _ _ true q73) :);
       (Iff.mp (Tropic.Op.ltNot q5 q6 q15) (HB.lt (Slot.I s)) q74 :)
     have q78 := fun (q59 : Tropic.Good q5 false false q16) => Tropic.Step.cmp_link _ q23 _ _ q72 q76 (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q15 q16 rfl _ _) q59)
     have q81 := fun (q79 : ¬Tropic.Good q5 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q30 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q79)
     have q84 := fun (q82 : ¬Tropic.Good q5 true false q55) => @Iff.mp (0 < q55) (¬Tropic.Good q5 true true q55) (Tropic.Op.ltNot q5 q30 q55) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q82)
     have q85 := Tropic.Step.prod_sign q5 (Slot.t s) q55 q14 rfl false false (Classical.byContradiction q81) (Classical.byContradiction q84)
     have q88 := fun (q86 : ¬Tropic.Good q5 true false q16) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q71) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q15 q16 rfl _ _) (@Tropic.Step.sign_cover q5 q16 q86))
     have q89 := Tropic.Step.prod_sign q5 q14 q16 q8 (Tropic.Op.divRow q5 q14 q15) false false q85 (Classical.byContradiction q88)
     have q91 := fun (q53 : Tropic.Good q5 true true q8) => Tropic.Step.prod_nz _ q14 _ q8 (Tropic.Op.divRow q5 q14 q15) q58 q78 (Tropic.Step.sign_zero _ _ q89 q53)
     have q93 := fun (q48 : ¬Tropic.Promo q5 true q8 (Slot.nu s)) => have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q44 q48) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 0))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q49 q50) :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q18 _ q8 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 0 _ 39 rfl rfl) _ _ q44 q8 _
       (Tropic.spot_intro q5 q18 2 q8 39 rfl rfl) (@Tropic.Op.subRow q5 q8 _))) _ q51 :); (Tropic.Lin.finish q5 q18 true q8 true (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q5 q18 2 q8 39 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 39 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 39 0))))) q52 0 (@Tropic.checked q5 q18 _ 39 rfl rfl) q91 :)
     have q94 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93)
     have q95 := Tropic.Step.prod_nz _ q14 _ q8 (Tropic.Op.divRow q5 q14 q15) q58 q78
     have q96 := Tropic.Step.prod_nz q5 (Slot.t s) (Slot.nu s) q9 rfl q47 (Tropic.Step.cmp_link _ q23 _ _ q94 q95)
     have q97 := Tropic.Mag.ofMul _ _ _ _ q43 _ _ q44 _ _ (Tropic.spot_intro q5 q18 4 q9 39 rfl rfl) rfl q96
     have q98 := Tropic.Mag.ofUnit _ _ q37 _ (Tropic.Mag.negUnit _ _ _ q97)
     have q99 := Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q42 _ q98)
     have q104 := Tropic.spot_intro q5 q18 16 (q12 / Slot.a s) 39 rfl rfl
     have q106 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q5 (Slot.t s) 2 q12 rfl) (Tropic.Op.castRow q5 2)
     have q107 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q18 15 q12 39 rfl rfl) _ _ q43 _ _ q106
     have q111 := fun (q105 : ¬Tropic.Promo q5 true (Slot.t s) q12) => have q108 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 15 q12 39 rfl rfl) q105 :); have q109 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true
       (Slot.t s) _ q107) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))) q108 :); (Tropic.Lin.finish q5 q18 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 39 14)) q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                            (Tropic.Pack.spot (Nat.pow 39 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 14)) 2))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 39 15)))) q109 1 (@Tropic.checked q5 q18 _ 39 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q30 (Slot.t s))
       (Slot.t_pos s)) :)
     have q112 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q111)
     have q115 := fun (q113 : Tropic.Good q5 false false (Slot.a s)⁻¹) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q30 q6) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ q31 (@Tropic.Step.of_zero q5 _ _ q113))
     have q116 := Tropic.Step.prod_nz q5 q12 ((Slot.a s)⁻¹) (q12 / Slot.a s) (Tropic.Op.divRow q5 q12 q6) (Tropic.Step.cmp_link _ q23 _ _ q112 q47) q115
     have q117 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q18 15 q12 39 rfl rfl) _ _ q28 _ _ q104 (Tropic.Op.divRow q5 q12 q6) q116
     have q119 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q18 17 q15 39 rfl rfl) _ _ (Tropic.spot_intro q5 q18 18 q16 39 rfl rfl) rfl (Tropic.Step.cmp_link _ q23 _ _ q72 q76)
     have q120 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 q37 _ (@Tropic.Mag.ofMul q5 q18 _ _ q43 _ _ q104 _ _ (@Tropic.spot_intro q5 q18 8 _ 39 rfl rfl) rfl (@Tropic.Step.prod_nz q5 _ _ _ rfl q47 q116))) _
       (Tropic.Mag.ofUnit _ _ q37 _ q119)
     have q122 := Tropic.spot_intro q5 q18 19 (Tropic.Step.cost q5 (slotCap z)) 39 rfl rfl
     have q123 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q40)
     have q124 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 q37 _ (@Tropic.Mag.negUnit q5 q18 _ (@Tropic.Mag.ofMul q5 q18 q14 _ (Tropic.spot_intro q5 q18 13 q14 39 rfl rfl) q16 _ (Tropic.spot_intro q5 q18 18 q16 39 rfl rfl) q8 _
       (Tropic.spot_intro q5 q18 2 q8 39 rfl rfl) (Tropic.Op.divRow q5 q14 q15) q95))) _ (Tropic.Mag.marked _ _ _ _ _ q122 q123)
     have q125 := Tropic.spot_intro q5 q18 20 (slotCap z) 39 rfl rfl
     have q126 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) (slotCap z) q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
     have q127 := Tropic.Mag.weak _ _ _ q23 _ _ q125 _ _ q122 (Tropic.Step.cost_lb q5 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q126) (Tropic.Mag.twoMark q5 q37)
     have q129 := Tropic.Op.flipMul q5 q9 (Tropic.Op.inv q5 2) (q9 / 2) (Tropic.Op.divRow q5 q9 2)
     have q130 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
     have q131 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q18 3 (q9 / 2) 39 rfl rfl) _ _ (Tropic.spot_intro q5 q18 4 q9 39 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q129 q130)
     have q132 := Tropic.Lin.rzPlus _ _ _ q131 _ (@Tropic.Lin.rzTimes q5 q18 _ (@Tropic.Lin.radd q5 q18 q11 _ (Tropic.spot_intro q5 q18 5 q11 39 rfl rfl) q10 _ (Tropic.spot_intro q5 q18 6 q10 39 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3
       (q9 / 2) 39 rfl rfl) (@Tropic.Op.subRow q5 _ q10)) 2)
     have q134 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 9 q13 39 rfl rfl)
     have q148 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q18 _ (@Tropic.Lin.radd q5 q18 q11 _ (Tropic.spot_intro q5 q18 5 q11 39 rfl rfl) q10 _ (Tropic.spot_intro q5 q18 6 q10 39 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3
       (q9 / 2) 39 rfl rfl) (@Tropic.Op.subRow q5 _ q10)) 2) _ (@Tropic.Lin.rzTimes q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 7 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 8 _ 39 rfl rfl) q10 _
       (Tropic.spot_intro q5 q18 6 q10 39 rfl rfl) (@Tropic.Op.subRow q5 q10 _)) 2)
     have q149 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q131 _ q148)
     have q152 := fun (q150 : ¬Tropic.Good q5 true false (Slot.nu s)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q93) (Tropic.Step.sign_cover _ _ q150)
     have q153 := Tropic.Step.prod_sign q5 (Slot.t s) (Slot.nu s) q9 rfl false false (Classical.byContradiction q81) (Classical.byContradiction q152)
     have q154 := Tropic.Lin.ofGood _ _ _ q11 false _ _ (Tropic.spot_intro q5 q18 4 q9 39 rfl rfl) q153
     have q155 := Tropic.Lin.plus _ _ _ _ _ q149 (Tropic.Pack.spot (Nat.pow 39 4)) q154
     have q157 := Tropic.spot_intro q5 q18 7 (Tropic.Op.sub q5 q10 (Slot.t s * (q12 / Slot.a s))) 39 rfl rfl
     have q158 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q10 (Slot.t s * (q12 / Slot.a s)))) (@Tropic.Op.leSub q5 q10 _) (@And.right _ _ b)
     have q159 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q157 q158) 2
     have q171 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 30 _ 39 rfl rfl) _ _ q125 _ _ q43 (@Tropic.Op.subRow q5 _ _)) 2) _ (@Tropic.Lin.rzNeg q5 q18 _ q107)
     have q173 := Tropic.spot_intro q5 q18 30 (Tropic.Op.sub q5 (Slot.t s) (slotCap z)) 39 rfl rfl
     have q174 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Slot.t s) (slotCap z))) (Tropic.Op.leSub q5 (Slot.t s) (slotCap z)) (And.right (@And.right _ _ qi1))
     have q175 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 30))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q173 q174) 2
     have q177 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q111)
     have q179 := fun (q170 : ¬Tropic.Cmp q5 q23 q12 (slotCap z)) => have q172 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 20))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q125 q170) 2 :);
       have q176 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q171) _ (Tropic.Lin.plus _ _ _ _ _ q172 _ q175) :);
       (Tropic.Lin.finish q5 q18 true q12 true (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.spot_intro q5 q18 15 q12 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 39 30)) (Tropic.Pack.spot (Nat.pow 39 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 15)) 1) (Tropic.Pack.swap
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 14)) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 20))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 39 30))) 2))) q176 0 (@Tropic.checked q5 q18 _ 39 rfl rfl) q177 :)
     have q180 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 15 q12 39 rfl rfl) _ _ q125 (Classical.byContradiction q179) (Tropic.Step.cmp_link _ q23 _ _ q112 q47) (Tropic.Mag.twoMark q5 q37)
     have q184 := Tropic.spot_intro q5 q18 21 (floorWide z) 39 rfl rfl
     have q185 := @Iff.mp _ (¬Tropic.Cmp q5 (slotCap z) (floorWide z) q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
     have q186 := Tropic.spot_intro q5 q18 22 (Tropic.Step.cost q5 (floorWide z)) 39 rfl rfl
     have q187 := Tropic.Mag.marked _ _ _ _ _ q186 (@Tropic.Mag.rightMark q5 q37 _ _ q40)
     have q188 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) (floorWide z) q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
     have q189 := Tropic.Mag.weak _ _ _ q23 _ _ q184 _ _ q186 (Tropic.Step.cost_lb q5 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q188) (Tropic.Mag.twoMark q5 q37)
     have q190 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q134) _ (Tropic.Mag.plus _ _ _ _ q187 _ q189)
     have q191 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 9 q13 39 rfl rfl) _ _ q184 q185 q27 _ q190 (@Tropic.checked q5 q18 _ 39 rfl rfl)
     have q192 := Tropic.spot_intro q5 q18 23 (Scale.v (Params.d z)) 39 rfl rfl
     have q193 := @Iff.mp _ (¬Tropic.Cmp q5 (floorWide z) (Scale.v (Params.d z)) q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
     have q194 := Tropic.spot_intro q5 q18 24 (Tropic.Step.cost q5 (Scale.v (Params.d z))) 39 rfl rfl
     have q195 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q37 _ _ (@Tropic.Mag.leftMark q5 q37 _ _ (@Tropic.Mag.rootMark q5 q37)))
     have q196 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) (Scale.v (Params.d z)) q13) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
     have q197 := Tropic.Mag.weak _ _ _ q23 _ _ q192 _ _ q194 (Tropic.Step.cost_lb q5 (Scale.v (Params.d z))) (Tropic.Step.cmp_z _ _ _ _ q196) (Tropic.Mag.twoMark q5 q37)
     have q198 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q194 q195) _ q197
     have q199 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q134) _ q198
     have q200 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 9 q13 39 rfl rfl) _ _ q192 q193 q27 _ q199 (@Tropic.checked q5 q18 _ 39 rfl rfl)
     have q202 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 25 q2.bar 39 rfl rfl) _ _ (Tropic.spot_intro q5 q18 9 q13 39 rfl rfl) (And.left q25) (Tropic.Step.cmp_z _ _ _ _ q26) (@Tropic.Mag.rightMark q5 q37 _ _
       (@Tropic.Mag.leftMark q5 q37 _ _ (@Tropic.Mag.rootMark q5 q37)))
     have q203 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 9 q13 39 rfl rfl) _ _ (Tropic.spot_intro q5 q18 25 q2.bar 39 rfl rfl) q26 q27 _ q202 (@Tropic.checked q5 q18 _ 39 rfl rfl)
     have q204 := Tropic.spot_intro q5 q18 26 (Scale.v q2.h) 39 rfl rfl
     have q205 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q18 27 _ 39 rfl rfl) (@Tropic.Mag.rightMark q5 q37 _ _ (@Tropic.Mag.rootMark q5 q37))
     have q206 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q2.h) q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q25))
     have q207 := Tropic.Mag.weak _ _ _ q23 _ _ q204 _ _ (@Tropic.spot_intro q5 q18 27 _ 39 rfl rfl) (Tropic.Step.cost_lb q5 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q206) (Tropic.Mag.twoMark q5 q37)
     have q208 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q134) _ (Tropic.Mag.plus _ _ _ _ q205 _ q207)
     have q209 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 9 q13 39 rfl rfl) _ _ q204 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q25))) q27 _ q208 (@Tropic.checked q5 q18 _ 39 rfl rfl)
     have q211 := Tropic.spot_intro q5 q18 28 (Scale.v q2.G) 39 rfl rfl
     have q212 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q18 29 _ 39 rfl rfl) q41
     have q213 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) (Scale.v q2.G) q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q25))
     have q214 := Tropic.Mag.weak _ _ _ q23 _ _ q211 _ _ (@Tropic.spot_intro q5 q18 29 _ 39 rfl rfl) (Tropic.Step.cost_lb q5 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q213) (Tropic.Mag.twoMark q5 q37)
     have q215 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q37 _ q134) _ (Tropic.Mag.plus _ _ _ _ q212 _ q214)
     have q216 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 9 q13 39 rfl rfl) _ _ q211 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q25))) q27 _ q215 (@Tropic.checked q5 q18 _ 39 rfl rfl)
     have q223 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q71)
     have q225 := fun (q1 : ¬Scale.Mod q2.G (hlog (2 / Slot.ell s))) => have q100 := (Tropic.Step.cmp_z q5 (Scale.v q2.G) (hlog (2 / Slot.ell s)) q13 q1 :); have q101 := (Tropic.Step.prod_nz q5 q9 (hlog
       (2 / Slot.ell s)) q10 rfl q96 q100 :); have q102 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q18 4 q9 39 rfl rfl) _ _ q24 _ _ (Tropic.spot_intro q5 q18 6 q10 39 rfl rfl) rfl q101 :); have q103 := (Tropic.Mag.ofUnit _ _ q37 _
       (Tropic.Mag.negUnit _ _ _ q102) :); have q118 := (Tropic.Mag.plus _ _ _ _ q103 _ (Tropic.Mag.ofUnit _ _ q37 _ q117) :); have q121 := (Tropic.Mag.plus _ _ _ _ q99 _ (Tropic.Mag.plus _ _ _ _ q118 _ q120) :); have q137 := (fun
       (q133 : Tropic.Cmp q5 q23 q10 q9) => have q135 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v q2.G) _ q134) _ (@Tropic.Mag.plus q5 q18 _ _ (@Tropic.Mag.ofUnit q5 q18 _ _ (Tropic.Mag.negUnit _ _ _ q102)) _
       (@Tropic.Mag.weak q5 q18 _ q23 q10 _ (Tropic.spot_intro q5 q18 6 q10 39 rfl rfl) q9 _ (Tropic.spot_intro q5 q18 4 q9 39 rfl rfl) q133 q101 (@Tropic.Mag.twoMark q5 _))) :); have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q18 9 q13 39 rfl rfl) _ _ q24 q1 q27 _ q135 (@Tropic.checked q5 q18 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q136 :) :); have q138 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q5 q18 4 q9 39 rfl rfl) q137 :); have q144 := (fun (q128 : ¬Tropic.Cmp q5 q23 q10 q11) => have q139 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q18 5 q11 39 rfl rfl) q128 :);
       have q140 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))) q139 2 :); have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 4)) q138 _ q140 :); have q142 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ false q10 _ q132) _ q141 :); (Tropic.Lin.finish q5 q18 false q10 false (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.spot_intro q5 q18 6 q10 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 4)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5))
       (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))) 2))) q142 1
       (@Tropic.checked q5 q18 _ 39 rfl rfl) q101 :) :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 6 q10 39 rfl rfl) _ _ (Tropic.spot_intro q5 q18 5 q11 39 rfl rfl) (Classical.byContradiction q144) q101
       (Tropic.Mag.twoMark q5 q37) :); have q146 := (Tropic.Mag.plus _ _ _ _ q124 _ (Tropic.Mag.plus _ _ _ _ q127 _ q145) :); have q164 := (fun (q161 : Tropic.Good q5 true false q11) => have q162 := (Tropic.Step.sign_zero _ _ q161
       (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q10) (@And.left _ _ b)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q144) q101 q162 :) :); have q166 := (fun (q147 : ¬Tropic.Promo q5 true q11 (Slot.t s * (q12 / Slot.a s))) =>
       have q156 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))) (@Tropic.Lin.ofNotPromo q5 q18 q11 _ _ _ (@Tropic.spot_intro q5 q18 8 _ 39 rfl rfl) q147) 2 :);
       have q160 := (Tropic.Lin.plus _ _ _ _ _ q155 _ (Tropic.Lin.plus _ _ _ _ _ q156 _ q159) :); (Tropic.Lin.finish q5 q18 true q11 false (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.spot_intro q5 q18 5 q11 39 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 4)) 1))) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))) 2))) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 39 8))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) 2))) q160 1 (@Tropic.checked q5 q18 _ 39 rfl rfl) q164 :) :); have q167 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q166) :); have q168 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q144) q101 :); have q169 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q18 5 q11 39 rfl rfl) _ _
       (@Tropic.spot_intro q5 q18 8 _ 39 rfl rfl) q167 q168 (Tropic.Mag.twoMark q5 q37) :); have q218 := (fun (q22 : Tropic.Cmp q5 q23 q15 q6) => have q181 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q169 _ q180) _
       (@Tropic.Mag.plus q5 q18 q37 _ (@Tropic.Mag.weak q5 q18 q37 q23 q15 _ (Tropic.spot_intro q5 q18 17 q15 39 rfl rfl) q6 _ (Tropic.spot_intro q5 q18 11 q6 39 rfl rfl) q22 (Tropic.Step.cmp_link _ q23 _ _ q72 q76)
       (Tropic.Mag.twoMark q5 q37)) _ (@Tropic.Mag.weak q5 q18 q37 q23 q8 _ (Tropic.spot_intro q5 q18 2 q8 39 rfl rfl) _ _ q44 q94 q95 (Tropic.Mag.twoMark q5 q37))) :); have q182 := (Tropic.Mag.plus _ _ _ _ q121 _
       (Tropic.Mag.plus _ _ _ _ q146 _ q181) :); have q183 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 9 q13 39 rfl rfl) _ _ q24 q1 q27 _ q182 (@Tropic.checked q5 q18 _ 39 rfl rfl) :);
       have q201 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q183 q191) q200 :); have q210 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q201 q203) q209 :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q210 q216) :) :); have q219 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q18 11 q6 39 rfl rfl) q218 :); have q220 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 11))) q219 2 :); have q221 := (Tropic.Lin.plus _ _ _ _ _ q220 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 32))) (@Tropic.Lin.ofGood q5 q18 _ q15 _ _ _ q64 q65) :); have q222 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q15 _ q21) _ q221 :); (Tropic.Lin.finish q5 q18 true q15 true (Tropic.Pack.spot (Nat.pow 39 17)) (@Tropic.spot_intro _ _ 17 _ 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 31)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 11)) 2)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 32)) (Tropic.Pack.spot (Nat.pow 39 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))))) (Tropic.Pack.plus
                                                            (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 32))))) q222 0
                                                            (@Tropic.checked q5 q18 _ 39 rfl rfl) q223 :)
     exact Classical.byContradiction q225)
  unfold Slot.self
  exact (d.mul n (by (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 _ _ _
                      let q2 := z.toSettings
                      let q3 := Scale.v q2.G
                      have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                      let q7 := Tropic.Step.one q6
                      have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.d z)) q2.bar q7) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                      have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                      have q11 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                            Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                            fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10
                        (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3)
                        fun h => Tropic.Step.cost q6 q3))) }) 3 (Tropic.Op.sub q6 (Slot.t t) (slotCap z)) 11 rfl rfl
                      have q12 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                            Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                            fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10
                        (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3)
                        fun h => Tropic.Step.cost q6 q3))) }) 4 (slotCap z) 11 rfl rfl
                      have q13 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                            Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                            fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10
                        (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3)
                        fun h => Tropic.Step.cost q6 q3))) }) 5 (Slot.t t) 11 rfl rfl
                      have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.subRow q6 (Slot.t t) (slotCap z))
                      have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 11 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q6 _ 1 _ 11 rfl rfl) (Tropic.Op.subRow q6 (Slot.t s) (Slot.t t))
                      have q16 := Tropic.Lin.ofZero _ _ true (Slot.t s) _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                      have q18 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q3 (slotCap z)) (floorWide z)) (Scale.v (Params.d z))) (Scale.v q2.r))
                        (Scale.v q2.h))
                      have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
                      have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                      have q21 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                            Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                            fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10
                        (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3)
                        fun h => Tropic.Step.cost q6 q3))) }) 6 (Tropic.Step.cost q6 (slotCap z)) 11 rfl rfl
                      have q22 := Tropic.Mag.marked _ _ _ _ _ q21 (Tropic.Mag.rightMark _ _ _ _ q20)
                      have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 11 rfl rfl))) _ q22
                      have q24 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (slotCap z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                      let q25 := Tropic.Step.two q6
                      have q26 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q3 (slotCap z)) (floorWide z)) (Scale.v (Params.d z))) (Scale.v q2.r))
                        (Scale.v q2.h))
                      have q27 := Tropic.Mag.weak _ _ _ q25 _ _ q12 _ _ q21 (Tropic.Step.cost_lb q6 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q24) q26
                      have q29 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (Slot.t s)
                      have q31 := fun (q28 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) q29 (Slot.t_pos s) (Tropic.Step.of_zero q6 (Slot.t s) true q28)
                      have q34 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                            Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                            fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10
                        (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3)
                        fun h => Tropic.Step.cost q6 q3))) }) 0 q7 11 rfl rfl
                      have q35 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                            Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                            fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10
                        (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3)
                        fun h => Tropic.Step.cost q6 q3))) }) 1 (Slot.t s) 11 rfl rfl
                      have q36 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                         Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                         fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h =>
                        Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                        Tropic.Step.cost q6 q3))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                      have q38 := @Iff.mp _ (¬Tropic.Cmp q6 (slotCap z) (floorWide z) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                      have q39 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (floorWide z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                      have q40 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                            Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                            fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10
                        (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3)
                        fun h => Tropic.Step.cost q6 q3))) }) 7 (floorWide z) 11 rfl rfl
                      have q41 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                            Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                            fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10
                        (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3)
                        fun h => Tropic.Step.cost q6 q3))) }) 8 (Tropic.Step.cost q6 (floorWide z)) 11 rfl rfl
                      have q42 := Tropic.Mag.weak _ _ _ q25 _ _ q40 _ _ q41 (Tropic.Step.cost_lb q6 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q39) q26
                      have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 8 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19))) _ q42
                      have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q34)) _ q43
                      have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q6 _ 7 _ 11 rfl rfl) q38 q9 _ q44 (@Tropic.checked q6 _ _ 11 rfl rfl)
                      have q46 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide z) (Scale.v (Params.d z)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                      have q47 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (Scale.v (Params.d z)) q7) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                      have q48 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                            Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                            fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10
                        (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3)
                        fun h => Tropic.Step.cost q6 q3))) }) 9 (Scale.v (Params.d z)) 11 rfl rfl
                      have q49 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                            Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                            fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10
                        (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3)
                        fun h => Tropic.Step.cost q6 q3))) }) 10 (Tropic.Step.cost q6 (Scale.v (Params.d z))) 11 rfl rfl
                      have q50 := Tropic.Mag.weak _ _ _ q25 _ _ q48 _ _ q49 (Tropic.Step.cost_lb q6 (Scale.v (Params.d z))) (Tropic.Step.cmp_z _ _ _ _ q47) q26
                      have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 10 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q19)) _ q50
                      have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q34)) _ q51
                      have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q6 _ 9 _ 11 rfl rfl) q46 q9 _ q52 (@Tropic.checked q6 _ _ 11 rfl rfl)
                      have q56 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                      have q57 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                            Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                            fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10
                        (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3)
                        fun h => Tropic.Step.cost q6 q3))) }) 12 (Scale.v q2.h) 11 rfl rfl
                      have q58 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                            Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                            fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10
                        (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3)
                        fun h => Tropic.Step.cost q6 q3))) }) 13 (Tropic.Step.cost q6 (Scale.v q2.h)) 11 rfl rfl
                      have q59 := Tropic.Mag.weak _ _ _ q25 _ _ q57 _ _ q58 (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q56) q26
                      have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 13 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q18)) _ q59
                      have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q34)) _ q60
                      have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q6 _ 12 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))) q9 _ q61 (@Tropic.checked q6 _ _ 11 rfl rfl)
                      have q63 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q3 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                      have q64 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                            Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                            fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10
                        (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3)
                        fun h => Tropic.Step.cost q6 q3))) }) 14 q3 11 rfl rfl
                      have q65 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                            Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                            fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10
                        (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3)
                        fun h => Tropic.Step.cost q6 q3))) }) 15 (Tropic.Step.cost q6 q3) 11 rfl rfl
                      have q66 := Tropic.Mag.weak _ _ _ q25 _ _ q64 _ _ q65 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q63) q26
                      have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q3 _ (@Tropic.spot_intro q6 _ 15 _ 11 rfl rfl) (@Tropic.Mag.leftMark q6 _ q3 _ q20)) _ q66
                      have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q34)) _ q67
                      have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q6 _ 14 q3 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))) q9 _ q68 (@Tropic.checked q6 _ _ 11 rfl rfl)
                      have q73 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.Op.leSub q6 (Slot.t t) (slotCap z)) (And.right (@And.right _ _ qi1))
                      have q74 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                            Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                            fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10
                        (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3)
                        fun h => Tropic.Step.cost q6 q3))) }) 2 (Slot.t s - Slot.t t) 11 rfl rfl
                      have q79 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q7 (Slot.t s - Slot.t t)) (@Iff.refl _) d
                      have q82 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h =>
                                                         Tropic.Op.sub q6 (Slot.t t) (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z))
                                                         fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h =>
                        Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h =>
                        Tropic.Step.cost q6 q3))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                      have q84 := fun (q1 : ¬Grow q3 (Slot.t s) 1) => have q71 := (fun (q17 : Tropic.Promo q6 true (Slot.t s) (slotCap z)) => have q32 := (Tropic.Mag.weak _ _ _ q25 _ _ (@Tropic.spot_intro q6 _ 1 _ 11 rfl rfl) _ _ q12
                        (Tropic.Step.promo_cmp _ _ _ _ q17) q31 q26 :); have q33 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q27 _ q32) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q1 q9 _ q33 q36 :);
                        have q54 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q45) q53 :); have q55 := (Tropic.Mag.joinOut _ _ _ _ q54 (@Tropic.Mag.forceOut q6 _ _ _ q7 _ q34 _ _
                        (@Tropic.spot_intro q6 _ 11 _ 11 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q6 _ _ _ _ _ (@Tropic.spot_intro q6 _ 11 _ 11 rfl rfl) q7 _ q34 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 _ _ _
                        (Tropic.Mag.leftMark _ _ _ _ q18))) (@Tropic.checked q6 _ _ 11 rfl rfl)) :); have q70 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q62) q69 :); (Tropic.Mag.finish _ _ q70 :) :);
                        have q72 := (Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q12 q71) :); have q77 := (fun (q10 : ¬Tropic.Promo q6 true (Slot.t s)
                        (Slot.t s - Slot.t t)) => have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q11 q73) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q74 q10) :); (Tropic.Lin.finish q6
                        ({ base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Slot.t s) (Tropic.fork q6 2 (fun h => Slot.t s - Slot.t t) fun h => Tropic.Op.sub q6 (Slot.t t)
                             (slotCap z))) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => slotCap z) fun h => Slot.t t) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (slotCap z)) fun h => floorWide z))) (Tropic.fork q6 11 (Tropic.fork q6 9
                        (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (floorWide z)) fun h => Scale.v (Params.d z)) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar)) (Tropic.fork q6 13
                        (Tropic.fork q6 12 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 14 (fun h => q3) fun h => Tropic.Step.cost q6 q3))) }) true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 11 1))
                        (@Tropic.spot_intro q6 _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                        (Tropic.Lin.plus _ _ _ _ _ q72 _ q75) 0 (@Tropic.checked q6 _ _ 11 rfl rfl) (@Iff.mp _ _ q29 (Slot.t_pos s)) :) :); have q78 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77) :);
                        have q80 := (Tropic.Mag.strong _ _ q3 _ _ _ q74 _ _ q34 q79 (Tropic.Step.cmp_link _ q25 _ _ q78 q31) :); have q81 := (Tropic.Mag.plus _ _ _ _ q80 _ (@Tropic.Mag.weak q6 _ q3 q25 _ _ q35 _ _ q74 q78 q31
                        (@Tropic.Mag.twoMark q6 q3)) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q1 q9 _ q81 q82 :); (Tropic.Mag.finish _ _ q83 :)
                      exact Classical.byContradiction q84)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qi1 _ _ _
                                                                 let q2 := z.toSettings
                                                                 let q3 := Scale.v q2.G
                                                                 have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                 let q7 := Tropic.Step.one q6
                                                                 have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.d z)) q2.bar q7) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                                 have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                 let q11 := Tropic.Step.zero q6
                                                                 have q13 := fun (q10 : Tropic.Good q6 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q6 true true (Slot.t t)) (Tropic.Op.ltNot q6 q11 (Slot.t t))
                                                                   (Slot.t_pos t) (Tropic.Step.of_zero q6 (Slot.t t) true q10)
                                                                 let q15 := HB.ell (Slot.I t)
                                                                 have q17 := fun (q14 : Tropic.Good q6 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q11 q15) (HB.ell_pos (Slot.I t))
                                                                   (Tropic.Step.of_zero q6 q15 true q14)
                                                                 have q18 := Tropic.Step.prod_nz q6 (Slot.t t) q15 (Slot.t t * Slot.ell t) rfl q13 q17
                                                                 let q19 := (Slot.a t)⁻¹
                                                                 let q20 := Slot.mu t / Slot.a t
                                                                 let q21 := slotCap z
                                                                 let q22 := Tropic.Op.sub q6 (Slot.nu t) q20
                                                                 let q23 := HB.ell (Slot.I s)
                                                                 let q24 := HB.b (Slot.I s)
                                                                 let q25 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h =>
                                                                                                    Slot.nu s) fun h => Slot.t t)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q15) fun h => Slot.t t * Slot.ell t) (Tropic.fork q6 5
                                                                                                    (fun h => q19) fun h => q20))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q21) fun h => q21)
                                                                                                    (Tropic.fork q6 9 (fun h => q22) fun h => floorWide z)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Tropic.Step.cost q6 (floorWide z))
                                                                                                    fun h => Scale.v (Params.d z)) (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6 (Scale.v (Params.d z))) fun h => q2.bar))))
                                                                                                    (Tropic.fork q6 22 (Tropic.fork q6 18 (Tropic.fork q6 16 (Tropic.fork q6 15 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6
                                                                   (Scale.v q2.h)) (Tropic.fork q6 17 (fun h => q3) fun h => Tropic.Step.cost q6 q3)) (Tropic.fork q6 20 (Tropic.fork q6 19 (fun h => Slot.nu s - Slot.nu t) fun h => Slot.nu t)
                                                                   (Tropic.fork q6 21 (fun h => Tropic.Op.sub q6 (Slot.t t) q21) fun h => Tropic.Op.sub q6 q19 q21))) (Tropic.fork q6 26 (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h =>
                                                                   Slot.ell s - Slot.ell t) fun h => q23) (Tropic.fork q6 25 (fun h => Tropic.Op.sub q6 q7 q23) fun h => Tropic.Op.sub q6 (Slot.mu s / Slot.b s) (Slot.nu s)))
                                                                   (Tropic.fork q6 28 (Tropic.fork q6 27 (fun h => Slot.mu s / Slot.b s) fun h => Tropic.Op.sub q6 q24 (HB.a (Slot.I s))) (Tropic.fork q6 29 (fun h => HB.a (Slot.I s)) fun h =>
                                                                   q24)))) }
                                                                 have q26 := Tropic.spot_intro q6 q25 4 (Slot.t t * Slot.ell t) 25 rfl rfl
                                                                 have q27 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t t * Slot.ell t)
                                                                 have q28 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q25 2 (Slot.t t) 25 rfl rfl) _ _ (Tropic.spot_intro q6 q25 3 q15 25 rfl rfl) _ _ q26 q27 q18
                                                                 let q29 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q3 q21) (floorWide z)) (Scale.v (Params.d z))) (Scale.v q2.r))
                                                                   (Scale.v q2.h)
                                                                 have q30 := Tropic.Op.divRow q6 (Slot.t t * Slot.ell t) (HB.a (Slot.I t))
                                                                 have q33 := fun (q31 : Tropic.Good q6 false false q19) => @Iff.mp (0 < HB.a (Slot.I t)) (¬Tropic.Good q6 true true (HB.a (Slot.I t))) (Tropic.Op.ltNot q6 q11 (HB.a
                                                                   (Slot.I t))) (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q19 rfl _ _) (@Tropic.Step.of_zero q6 q19 _ q31))
                                                                 have q34 := Tropic.Step.prod_nz q6 (Slot.t t * Slot.ell t) q19 q20 q30 q18 q33
                                                                 have q35 := Tropic.Mag.ofMul _ _ _ _ q26 _ _ (Tropic.spot_intro q6 q25 5 q19 25 rfl rfl) _ _ (Tropic.spot_intro q6 q25 6 q20 25 rfl rfl) q30 q34
                                                                 have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q28) _ (Tropic.Mag.ofUnit _ _ q29 _ q35)
                                                                 have q37 := Tropic.spot_intro q6 q25 7 (Tropic.Step.cost q6 q21) 25 rfl rfl
                                                                 have q38 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q29 _ _ (@Tropic.Mag.leftMark q6 q29 _ _ (@Tropic.Mag.rootMark q6 q29)))
                                                                 have q39 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q38)
                                                                 have q40 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q37 q39) 2
                                                                 have q41 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q21 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                 let q42 := Tropic.Step.two q6
                                                                 have q43 := Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q6 q25 8 q21 25 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q6 q21) (Tropic.Step.cmp_z _ _ _ _ q41)
                                                                   (Tropic.Mag.twoMark q6 q29)
                                                                 have q44 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.times _ _ _ _ q43 2)
                                                                 have q45 := Tropic.spot_intro q6 q25 1 (Slot.nu s) 25 rfl rfl
                                                                 have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q25 _ (@Tropic.Lin.radd q6 q25 _ _ (@Tropic.spot_intro q6 q25 19 _ 25 rfl rfl) _ _
                                                                   (@Tropic.spot_intro q6 q25 20 _ 25 rfl rfl) _ _ q45 (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.rzNeg q6 q25 _ (@Tropic.Lin.radd q6 q25 q22 _
                                                                   (Tropic.spot_intro q6 q25 9 q22 25 rfl rfl) q20 _ (Tropic.spot_intro q6 q25 6 q20 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 20 _ 25 rfl rfl) (@Tropic.Op.subRow q6 _ q20)))
                                                                 have q48 := Tropic.spot_intro q6 q25 19 (Slot.nu s - Slot.nu t) 25 rfl rfl
                                                                 have q60 := Tropic.spot_intro q6 q25 22 (Tropic.Op.sub q6 q19 q21) 25 rfl rfl
                                                                 have q61 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q19 q21)) (Tropic.Op.leSub q6 q19 q21) (And.left (@And.right _ _ qi1))
                                                                 have q66 := fun (q64 : Tropic.Good q6 true true q19) => @Iff.mp (0 < HB.a (Slot.I t)) (¬Tropic.Good q6 true true (HB.a (Slot.I t))) (Tropic.Op.ltNot q6 q11 (HB.a (Slot.I t)))
                                                                   (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q19 rfl _ _) q64)
                                                                 have q68 := fun (q58 : ¬Tropic.Promo q6 true q19 q21) => have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q25 8 q21 25 rfl rfl) q58 :);
                                                                   have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22)))
                                                                   (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q60 q61) :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q25 _ q19 _ (@Tropic.Lin.radd q6 q25 _ _
                                                                   (@Tropic.spot_intro q6 q25 22 _ 25 rfl rfl) q21 _ (Tropic.spot_intro q6 q25 8 q21 25 rfl rfl) q19 _ (Tropic.spot_intro q6 q25 5 q19 25 rfl rfl)
                                                                   (@Tropic.Op.subRow q6 q19 q21))) _ q62 :); (Tropic.Lin.finish q6 q25 true q19 true (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.spot_intro q6 q25 5 q19 25 rfl rfl)
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 22)) (Tropic.Pack.spot (Nat.pow 25 8)))
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))))) q63 0 (@Tropic.checked q6 q25 _ 25 rfl rfl) q66 :)
                                                                 have q69 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68)
                                                                 have q70 := Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q6 q25 5 q19 25 rfl rfl) _ _ (Tropic.spot_intro q6 q25 8 q21 25 rfl rfl) q69 q33 (Tropic.Mag.twoMark q6 q29)
                                                                 have q72 := Tropic.spot_intro q6 q25 23 (Slot.ell s - Slot.ell t) 25 rfl rfl
                                                                 have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q25 _ (@Tropic.Lin.radd q6 q25 _ _ q72 q15 _ (Tropic.spot_intro q6 q25 3 q15 25 rfl rfl) q23 _
                                                                   (@Tropic.spot_intro q6 q25 24 q23 25 rfl rfl) (@Tropic.Op.subRow q6 q23 q15))) _ (@Tropic.Lin.rzNeg q6 q25 _ (@Tropic.Lin.radd q6 q25 _ _
                                                                   (@Tropic.spot_intro q6 q25 25 _ 25 rfl rfl) q23 _ (@Tropic.spot_intro q6 q25 24 q23 25 rfl rfl) q7 _ (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl)
                                                                   (@Tropic.Op.subRow q6 q7 q23)))
                                                                 have q79 := fun (q77 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q7 q23)) => @Iff.mp (q23 < 1) _ (Tropic.Op.ltNot q6 q23 q7) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                   (@Tropic.Op.leSub q6 q7 q23) (@Tropic.Step.sign_cover q6 _ q77))
                                                                 have q80 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q6 q25 25 _ 25 rfl rfl) (Classical.byContradiction q79)
                                                                 have q86 := fun (q71 : ¬Tropic.Cmp q6 q42 q15 q7) => have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl) q71 :);
                                                                   have q76 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q74) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q75 :); have q83 := (fun
                                                                   (q73 : ¬Tropic.Promo q6 false q15 (Slot.ell s - Slot.ell t)) => have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 23))
                                                                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q72 q73) (Tropic.Pack.spot (Nat.pow 25 25)) q80 :); (Tropic.Lin.finish q6 q25 true q15 true (Tropic.Pack.spot (Nat.pow 25 3))
                                                                   (Tropic.spot_intro q6 q25 3 q15 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 25 23)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 24))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 25 25)) (Tropic.Pack.spot (Nat.pow 25 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 23)) (Tropic.Pack.spot (Nat.pow 25 25)))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q81) 0
                                                                   (@Tropic.checked q6 q25 _ 25 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q11 q15) (HB.ell_pos (Slot.I t))) :) :); have q84 := (Tropic.Step.promo_cmp _ _ _ _
                                                                   (Classical.byContradiction q83) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ q72 _ _ (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e)
                                                                   (Tropic.Step.cmp_link _ q42 _ _ q84 q17) _ (@Tropic.Mag.plus q6 q25 q3 _ (@Tropic.Mag.strong q6 q25 q3 q42 q7 _ (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl) q15 _
                                                                   (Tropic.spot_intro q6 q25 3 q15 25 rfl rfl) q71 q9) _ (@Tropic.Mag.weak q6 q25 q3 q42 q15 _ (Tropic.spot_intro q6 q25 3 q15 25 rfl rfl) _ _ q72 q84 q17
                                                                   (Tropic.Mag.twoMark q6 q3))) (@Tropic.checked q6 q25 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :)
                                                                 have q87 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q25 3 q15 25 rfl rfl) _ _ (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl) (Classical.byContradiction q86) q17
                                                                   (Tropic.Mag.twoMark q6 q29)
                                                                 have q90 := Tropic.spot_intro q6 q25 21 (Tropic.Op.sub q6 (Slot.t t) q21) 25 rfl rfl
                                                                 have q91 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t t) q21)) (Tropic.Op.leSub q6 (Slot.t t) q21) (And.right (@And.right _ _ qi1))
                                                                 have q95 := fun (q88 : ¬Tropic.Cmp q6 q42 (Slot.t t) q21) => have q89 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q25 8 q21 25 rfl rfl) q88 :);
                                                                   have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))) (Tropic.Lin.ofGood _ _ _
                                                                   (Slot.t t) _ _ _ q90 q91) :); have q93 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q25 _ _ _ (@Tropic.Lin.radd q6 q25 _ _
                                                                   (@Tropic.spot_intro q6 q25 21 _ 25 rfl rfl) q21 _ (Tropic.spot_intro q6 q25 8 q21 25 rfl rfl) _ _ (Tropic.spot_intro q6 q25 2 (Slot.t t) 25 rfl rfl)
                                                                   (@Tropic.Op.subRow q6 _ q21))) _ q92 :); (Tropic.Lin.finish q6 q25 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q6 q25 2 (Slot.t t) 25 rfl rfl)
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 21)) (Tropic.Pack.spot (Nat.pow 25 8)))
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))))) q93 0 (@Tropic.checked q6 q25 _ 25 rfl rfl) (@Iff.mp _ _
                                                                   (Tropic.Op.ltNot q6 q11 (Slot.t t)) (Slot.t_pos t)) :)
                                                                 have q96 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q25 2 (Slot.t t) 25 rfl rfl) _ _ (Tropic.spot_intro q6 q25 8 q21 25 rfl rfl) (Classical.byContradiction q95) q13
                                                                   (Tropic.Mag.twoMark q6 q29)
                                                                 have q100 := Tropic.spot_intro q6 q25 10 (floorWide z) 25 rfl rfl
                                                                 have q101 := @Iff.mp _ (¬Tropic.Cmp q6 q21 (floorWide z) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                                 have q102 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl)
                                                                 have q103 := Tropic.spot_intro q6 q25 11 (Tropic.Step.cost q6 (floorWide z)) 25 rfl rfl
                                                                 have q104 := Tropic.Mag.marked _ _ _ _ _ q103 (@Tropic.Mag.rightMark q6 q29 _ _ q38)
                                                                 have q105 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (floorWide z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                 have q106 := Tropic.Mag.weak _ _ _ q42 _ _ q100 _ _ q103 (Tropic.Step.cost_lb q6 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q6 q29)
                                                                 have q107 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q102) _ (Tropic.Mag.plus _ _ _ _ q104 _ q106)
                                                                 have q108 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl) _ _ q100 q101 q9 _ q107 (@Tropic.checked q6 q25 _ 25 rfl rfl)
                                                                 have q109 := Tropic.spot_intro q6 q25 12 (Scale.v (Params.d z)) 25 rfl rfl
                                                                 have q110 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide z) (Scale.v (Params.d z)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                                 have q111 := Tropic.spot_intro q6 q25 13 (Tropic.Step.cost q6 (Scale.v (Params.d z))) 25 rfl rfl
                                                                 have q112 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q29 _ _ (@Tropic.Mag.leftMark q6 q29 _ _ (@Tropic.Mag.rootMark q6 q29)))
                                                                 have q113 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (Scale.v (Params.d z)) q7) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                                 have q114 := Tropic.Mag.weak _ _ _ q42 _ _ q109 _ _ q111 (Tropic.Step.cost_lb q6 (Scale.v (Params.d z))) (Tropic.Step.cmp_z _ _ _ _ q113) (Tropic.Mag.twoMark q6 q29)
                                                                 have q115 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q111 q112) _ q114
                                                                 have q116 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q102) _ q115
                                                                 have q117 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl) _ _ q109 q110 q9 _ q116 (@Tropic.checked q6 q25 _ 25 rfl rfl)
                                                                 have q119 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q25 14 q2.bar 25 rfl rfl) _ _ (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl) (And.left q4)
                                                                   (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q6 q29 _ _ (@Tropic.Mag.leftMark q6 q29 _ _ (@Tropic.Mag.rootMark q6 q29)))
                                                                 have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q25 14 q2.bar 25 rfl rfl) q8 q9 _ q119
                                                                   (@Tropic.checked q6 q25 _ 25 rfl rfl)
                                                                 have q121 := Tropic.spot_intro q6 q25 15 (Scale.v q2.h) 25 rfl rfl
                                                                 have q122 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q25 16 _ 25 rfl rfl) (@Tropic.Mag.rightMark q6 q29 _ _ (@Tropic.Mag.rootMark q6 q29))
                                                                 have q123 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                                                                 have q124 := Tropic.Mag.weak _ _ _ q42 _ _ q121 _ _ (@Tropic.spot_intro q6 q25 16 _ 25 rfl rfl) (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q123)
                                                                   (Tropic.Mag.twoMark q6 q29)
                                                                 have q125 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q102) _ (Tropic.Mag.plus _ _ _ _ q122 _ q124)
                                                                 have q126 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl) _ _ q121 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))) q9 _ q125
                                                                   (@Tropic.checked q6 q25 _ 25 rfl rfl)
                                                                 have q128 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q38)
                                                                 have q129 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q25 18 _ 25 rfl rfl) q128
                                                                 have q130 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q3 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                                                                 have q131 := Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q6 q25 17 q3 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q25 18 _ 25 rfl rfl) (Tropic.Step.cost_lb q6 q3)
                                                                   (Tropic.Step.cmp_z _ _ _ _ q130) (Tropic.Mag.twoMark q6 q29)
                                                                 have q132 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q102) _ (Tropic.Mag.plus _ _ _ _ q129 _ q131)
                                                                 have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q25 17 q3 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                   (@And.right _ _ (@And.right _ _ q4))) q9 _ q132 (@Tropic.checked q6 q25 _ 25 rfl rfl)
                                                                 have q143 := Tropic.spot_intro q6 q25 20 (Slot.nu t) 25 rfl rfl
                                                                 have q144 := Tropic.Lin.radd _ _ _ _ q48 _ _ q143 _ _ q45 (Tropic.Op.subRow q6 (Slot.nu s) (Slot.nu t))
                                                                 have q145 := Tropic.Lin.rzPlus _ _ _ q144 _ (@Tropic.Lin.rzPlus q6 q25 _ (@Tropic.Lin.radd q6 q25 _ _ (@Tropic.spot_intro q6 q25 26 _ 25 rfl rfl) _ _ q45 _ _
                                                                   (@Tropic.spot_intro q6 q25 27 _ 25 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.radd q6 q25 q22 _ (Tropic.spot_intro q6 q25 9 q22 25 rfl rfl) q20 _
                                                                   (Tropic.spot_intro q6 q25 6 q20 25 rfl rfl) _ _ q143 (@Tropic.Op.subRow q6 _ q20)))
                                                                 have q154 := Tropic.spot_intro q6 q25 27 (Slot.mu s / Slot.b s) 25 rfl rfl
                                                                 have q158 := fun (q156 : ¬Tropic.Good q6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q11 (Slot.t s))
                                                                   (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q156)
                                                                 have q161 := fun (q159 : ¬Tropic.Good q6 true false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q6 true true q23) (Tropic.Op.ltNot q6 q11 q23) (HB.ell_pos (Slot.I s))
                                                                   (Tropic.Step.sign_cover _ _ q159)
                                                                 have q162 := Tropic.Step.prod_sign q6 (Slot.t s) q23 (Slot.t s * Slot.ell s) rfl false false (Classical.byContradiction q158) (Classical.byContradiction q161)
                                                                 let q163 := Tropic.Op.inv q6 q24
                                                                 have q165 := Tropic.Lin.ofZero _ _ true q24 _ (@Tropic.Lin.rzNeg q6 q25 _ (@Tropic.Lin.radd q6 q25 _ _ (@Tropic.spot_intro q6 q25 28 _ 25 rfl rfl) _ _
                                                                   (@Tropic.spot_intro q6 q25 29 _ 25 rfl rfl) q24 _ (Tropic.spot_intro q6 q25 30 q24 25 rfl rfl) (@Tropic.Op.subRow q6 q24 _)))
                                                                 have q166 := Tropic.spot_intro q6 q25 29 (HB.a (Slot.I s)) 25 rfl rfl
                                                                 have q167 := Tropic.Step.inv_good q6 (HB.a (Slot.I s)) ((Slot.a s)⁻¹) rfl true false
                                                                 have q170 := fun (q168 : ¬Tropic.Good q6 true false (Slot.a s)⁻¹) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q6 true true (HB.a (Slot.I s))) (Tropic.Op.ltNot q6 q11 (HB.a
                                                                   (Slot.I s))) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ _ rfl _ _) (@Tropic.Step.sign_cover q6 _ q168))
                                                                 have q171 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ q166 (Iff.mp q167 (Classical.byContradiction q170))
                                                                 have q174 := fun (q172 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q24 (HB.a (Slot.I s)))) => Iff.mp (Tropic.Op.ltNot q6 (HB.a (Slot.I s)) q24) (HB.lt (Slot.I s))
                                                                   (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q24 _) (@Tropic.Step.sign_cover q6 _ q172))
                                                                 have q175 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q6 q25 28 _ 25 rfl rfl) (Classical.byContradiction q174)
                                                                 have q176 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 29)) q171 (Tropic.Pack.spot (Nat.pow 25 28)) q175
                                                                 have q178 := fun (q164 : ¬Tropic.Good q6 true false q24) => Tropic.Lin.finish q6 q25 true q24 false (Tropic.Pack.spot (Nat.pow 25 30))
                                                                   (Tropic.spot_intro q6 q25 30 q24 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 28)) (Tropic.Pack.spot
                                                                   (Nat.pow 25 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 30))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 29)) (Tropic.Pack.spot (Nat.pow 25 28))))
                                                                   (Tropic.Lin.plus _ _ _ _ _ q165 _ q176) 0 (@Tropic.checked q6 q25 _ 25 rfl rfl) q164
                                                                 have q179 := Iff.mpr (Tropic.Step.inv_good q6 q24 q163 rfl true false) (Classical.byContradiction q178)
                                                                 have q180 := Tropic.Step.prod_sign q6 (Slot.t s * Slot.ell s) q163 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q6 (Slot.t s * Slot.ell s) q24) false false q162 q179
                                                                 have q181 := fun (q155 : Tropic.Promo q6 false q22 (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q155 q180
                                                                 have q182 := Tropic.spot_intro q6 q25 26 (Tropic.Op.sub q6 (Slot.mu s / Slot.b s) (Slot.nu s)) 25 rfl rfl
                                                                 have q183 := Tropic.Op.leSub q6 (Slot.mu s / Slot.b s) (Slot.nu s)
                                                                 have q184 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.mu s / Slot.b s) (Slot.nu s))) q183 (And.left (Slot.nu_bounds s))
                                                                 have q198 := Tropic.checked q6 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) 2) (Tropic.Pack.times
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))))) 25 rfl rfl
                                                                 have q203 := fun (q1 : ¬Grow q3 (Slot.nu s) 1) => have q54 := (fun (q49 : Tropic.Cmp q6 q42 (Slot.nu s) (Slot.nu s - Slot.nu t)) =>
                                                                   have q50 := (Tropic.Step.cmp_link _ _ _ _ q49 (Tropic.Step.cmp_z q6 q3 (Slot.nu s) q7 q1) :); have q51 := (Tropic.Mag.strong _ _ q3 _ _ _ q48 _ _
                                                                   (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) n) q50 :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ q48 q49 (Tropic.Step.cmp_z q6 q3
                                                                   (Slot.nu s) q7 q1) (Tropic.Mag.twoMark q6 q3) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl) _ _ q45 q1 q9 _
                                                                   (Tropic.Mag.plus _ _ _ _ q51 _ q52) (@Tropic.checked q6 q25 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q53 :) :); have q55 := (Tropic.Lin.plus q6 q25 false (Slot.nu s)
                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot (Nat.pow 25 20))) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 6)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20)))))) (Tropic.Lin.ofZero _ _ false (Slot.nu s) _ q47) (Tropic.Pack.spot (Nat.pow 25 19))
                                                                   (Tropic.Lin.ofSmall _ _ false _ false _ _ q48 q54) :); have q135 := (fun (q56 : Tropic.Cmp q6 q42 (Slot.nu s) q20) => have q57 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _
                                                                   (Tropic.spot_intro q6 q25 6 q20 25 rfl rfl) q56 (Tropic.Step.cmp_z q6 q3 (Slot.nu s) q7 q1) (Tropic.Mag.twoMark q6 q29) :); have q97 := (Tropic.Mag.plus _ _ _ _
                                                                   (Tropic.Mag.plus _ _ _ _ q57 _ q70) _ (Tropic.Mag.plus _ _ _ _ q87 _ q96) :); have q98 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q36 _ q44) _ q97 :);
                                                                   have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl) _ _ q45 q1 q9 _ q98 (@Tropic.checked q6 q25 _ 25 rfl rfl) :);
                                                                   have q118 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q99 q108) q117 :); have q127 := (Tropic.Mag.joinOut _ _ _ _
                                                                   (Tropic.Mag.joinOut _ _ _ _ q118 q120) q126 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q127 q133) :) :); have q136 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                   (Tropic.spot_intro q6 q25 6 q20 25 rfl rfl) q135 :); have q140 := (fun (q46 : ¬Tropic.Cmp q6 q42 (Slot.nu s) q22) => have q137 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                   (Tropic.spot_intro q6 q25 9 q22 25 rfl rfl) q46 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) q136 (Tropic.Pack.spot (Nat.pow 25 9)) q137 :);
                                                                   (Tropic.Lin.finish q6 q25 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 25 1)) q45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot (Nat.pow 25 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))
                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 25 20)))))) (Tropic.Pack.spot (Nat.pow 25 19))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 9))))
                                                                   (Tropic.Lin.plus _ _ _ _ _ q55 _ q138) 0 (@Tropic.checked q6 q25 _ 25 rfl rfl) (Tropic.Step.cmp_z q6 q3 (Slot.nu s) q7 q1) :) :);
                                                                   have q141 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q6 q25 9 q22 25 rfl rfl) (Classical.byContradiction q140) (Tropic.Step.cmp_z q6 q3 (Slot.nu s) q7 q1)
                                                                   (Tropic.Mag.twoMark q6 q29) :); have q147 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q140) (Tropic.Step.cmp_z q6 q3 (Slot.nu s) q7 q1) :); have q152 := (fun
                                                                   (q146 : Tropic.Promo q6 true q22 (Slot.nu s - Slot.nu t)) => have q148 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q146) q147 :);
                                                                   have q149 := (Tropic.Mag.strong _ _ q3 _ _ _ q48 _ _ (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) n) q148 :);
                                                                   have q150 := (Tropic.Mag.plus _ _ _ _ q149 _ (@Tropic.Mag.plus q6 q25 q3 _ (@Tropic.Mag.weak q6 q25 q3 q42 _ _ q45 q22 _ (Tropic.spot_intro q6 q25 9 q22 25 rfl rfl)
                                                                   (Classical.byContradiction q140) (Tropic.Step.cmp_z q6 q3 (Slot.nu s) q7 q1) (Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q25 q3 q42 q22 _
                                                                   (Tropic.spot_intro q6 q25 9 q22 25 rfl rfl) _ _ q48 (Tropic.Step.promo_cmp _ _ _ _ q146) q147 (Tropic.Mag.twoMark q6 q3))) :); have q151 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                   (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl) _ _ q45 q1 q9 _ q150 (@Tropic.checked q6 q25 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q151 :) :);
                                                                   have q153 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q145) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19)))
                                                                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q48 q152) :); have q191 := (fun (q188 : Tropic.Good q6 true false q22) => have q189 := (Tropic.Step.sign_zero _ _ q188 (@Iff.mp _ _
                                                                   (@Tropic.Op.leSub q6 _ q20) (@And.right _ _ (@Slot.nu_bounds t))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q140) (Tropic.Step.cmp_z q6 q3
                                                                   (Slot.nu s) q7 q1) q189 :) :); have q193 := (fun (q142 : ¬Tropic.Cmp q6 q42 q22 q20) => have q185 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                   (Tropic.spot_intro q6 q25 6 q20 25 rfl rfl) q142 :); have q186 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 26)))
                                                                   (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q182 q184) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q185 :); have q187 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                   (Nat.pow 25 27)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q154 q181) _ q186 :); (Tropic.Lin.finish q6 q25 true q22 false (Tropic.Pack.spot (Nat.pow 25 9))
                                                                   (Tropic.spot_intro q6 q25 9 q22 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19))
                                                                   (Tropic.Pack.spot (Nat.pow 25 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 25 26)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 27)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 26))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 25 6)))))) (Tropic.Lin.plus _ _ _ _ _ q153 _ q187) 0 (@Tropic.checked q6 q25 _ 25 rfl rfl) q191 :) :); have q194 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                   (Tropic.spot_intro q6 q25 9 q22 25 rfl rfl) _ _ (Tropic.spot_intro q6 q25 6 q20 25 rfl rfl) (Classical.byContradiction q193) q147 (Tropic.Mag.twoMark q6 q29) :);
                                                                   have q195 := (Tropic.Mag.plus _ _ _ _ q87 _ (Tropic.Mag.plus _ _ _ _ q96 _ q194) :); have q196 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q141 _ q70) _ q195 :);
                                                                   have q197 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q36 _ q44) _ q196 :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                   (Tropic.spot_intro q6 q25 0 q7 25 rfl rfl) _ _ q45 q1 q9 _ q197 q198 :); have q200 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q199 q108) q117 :);
                                                                   have q201 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q200 q120) q126 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q201 q133) :)
                                                                 exact Classical.byContradiction q203))).mul l (by 
                                                (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1 qi2 _ _
                                                 let q2 := z.toSettings
                                                 let q3 := Scale.v q2.G
                                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                 let q7 := slotCap z
                                                 let q8 := Tropic.Step.one q6
                                                 let q9 := HB.ell (Slot.I s)
                                                 let q10 := Slot.t s * Slot.ell s
                                                 let q11 := HB.ell (Slot.I t)
                                                 let q12 := (Slot.a t)⁻¹
                                                 let q13 := Slot.mu t / Slot.a t
                                                 let q14 := Tropic.Op.sub q6 (Slot.nu t) q13
                                                 let q15 := HB.b (Slot.I s)
                                                 have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 let q17 : (Tropic.Basis q6) := { base := 33, env := Tropic.fork q6 19 (Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Slot.t s - Slot.t t) fun h => q8)
                                                                                    (Tropic.fork q6 2 (fun h => Slot.t s) (Tropic.fork q6 3 (fun h => q9) fun h => q10))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Scale.v
                                                                                    (Scale.of 2 Scale.instBot._proof_1)) fun h => Tropic.Op.sub q6 (Slot.t t) q7) (Tropic.fork q6 7 (fun h => q7) (Tropic.fork q6 8 (fun h => Slot.t t) fun h =>
                                                                                    Slot.t s * Slot.nu s)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Slot.nu s) fun h => q11) (Tropic.fork q6 12 (fun h =>
                                                                                    Slot.t t * Slot.ell t) (Tropic.fork q6 13 (fun h => q12) fun h => q13))) (Tropic.fork q6 16 (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 q7) fun h =>
                                                                                    floorWide z) (Tropic.fork q6 17 (fun h => Tropic.Step.cost q6 (floorWide z)) (Tropic.fork q6 18 (fun h => Scale.v (Params.d z)) fun h => Tropic.Step.cost q6
                                                                                    (Scale.v (Params.d z))))))) (Tropic.fork q6 29 (Tropic.fork q6 24 (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q2.bar) fun h => Scale.v q2.h)
                                                   (Tropic.fork q6 22 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) (Tropic.fork q6 23 (fun h => q3) fun h => Tropic.Step.cost q6 q3))) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h =>
                                                   Tropic.Op.sub q6 q12 q7) fun h => Slot.ell s - Slot.ell t) (Tropic.fork q6 27 (fun h => Tropic.Op.sub q6 q8 q9) (Tropic.fork q6 28 (fun h => Slot.nu s - Slot.nu t) fun h => Slot.nu t))))
                                                   (Tropic.fork q6 34 (Tropic.fork q6 31 (Tropic.fork q6 30 (fun h => q14) fun h => Tropic.Op.sub q6 (Slot.mu s / Slot.b s) (Slot.nu s)) (Tropic.fork q6 32 (fun h => Slot.mu s / Slot.b s)
                                                   (Tropic.fork q6 33 (fun h => Tropic.Op.sub q6 q15 (HB.a (Slot.I s))) fun h => HB.a (Slot.I s)))) (Tropic.fork q6 36 (Tropic.fork q6 35 (fun h => q15) fun h => 2) (Tropic.fork q6 37
                                                   (fun h => Tropic.Op.sub q6 (Scale.v ⊥) 2) (Tropic.fork q6 38 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))))))) }
                                                 have q18 := Tropic.spot_intro q6 q17 6 (Tropic.Op.sub q6 (Slot.t t) q7) 33 rfl rfl
                                                 have q19 := Tropic.Lin.radd _ _ _ _ q18 _ _ (Tropic.spot_intro q6 q17 7 q7 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 8 (Slot.t t) 33 rfl rfl) (Tropic.Op.subRow q6 (Slot.t t) q7)
                                                 have q20 := Tropic.spot_intro q6 q17 0 (Slot.t s - Slot.t t) 33 rfl rfl
                                                 have q21 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro q6 q17 8 (Slot.t t) 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 (Slot.t s) 33 rfl rfl) (Tropic.Op.subRow q6 (Slot.t s)
                                                   (Slot.t t))
                                                 have q22 := Tropic.Lin.ofZero _ _ true (Slot.t s) _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
                                                 have q24 := Tropic.spot_intro q6 q17 9 (Slot.t s * Slot.nu s) 33 rfl rfl
                                                 have q25 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                 have q26 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.d z)) q2.bar q8) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                                 have q27 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q8 (And.left q25) (Tropic.Step.cmp_z _ _ _ _ q26)
                                                 have q28 := Tropic.spot_intro q6 q17 12 (Slot.t t * Slot.ell t) 33 rfl rfl
                                                 let q30 := Tropic.Step.zero q6
                                                 have q32 := fun (q29 : Tropic.Good q6 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q6 true true (Slot.t t)) (Tropic.Op.ltNot q6 q30 (Slot.t t)) (Slot.t_pos t)
                                                   (Tropic.Step.of_zero q6 (Slot.t t) true q29)
                                                 have q35 := fun (q33 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q30 q11) (HB.ell_pos (Slot.I t))
                                                   (Tropic.Step.of_zero q6 q11 true q33)
                                                 have q36 := Tropic.Step.prod_nz q6 (Slot.t t) q11 (Slot.t t * Slot.ell t) rfl q32 q35
                                                 have q37 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q17 8 (Slot.t t) 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 11 q11 33 rfl rfl) _ _ q28 rfl q36
                                                 let q38 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q3 q7) (floorWide z)) (Scale.v (Params.d z))) (Scale.v q2.r)) (Scale.v q2.h)
                                                 have q40 := Tropic.Op.divRow q6 (Slot.t t * Slot.ell t) (HB.a (Slot.I t))
                                                 have q43 := fun (q41 : Tropic.Good q6 false false q12) => @Iff.mp (0 < HB.a (Slot.I t)) (¬Tropic.Good q6 true true (HB.a (Slot.I t))) (Tropic.Op.ltNot q6 q30 (HB.a (Slot.I t))) (HB.a_pos
                                                   (Slot.I t)) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q12 rfl _ _) (@Tropic.Step.of_zero q6 q12 _ q41))
                                                 have q44 := Tropic.Step.prod_nz q6 (Slot.t t * Slot.ell t) q12 q13 q40 q36 q43
                                                 have q45 := Tropic.Mag.ofMul _ _ _ _ q28 _ _ (Tropic.spot_intro q6 q17 13 q12 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 14 q13 33 rfl rfl) q40 q44
                                                 have q46 := Tropic.spot_intro q6 q17 15 (Tropic.Step.cost q6 q7) 33 rfl rfl
                                                 have q47 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q38 _ _ (@Tropic.Mag.leftMark q6 q38 _ _ (@Tropic.Mag.rootMark q6 q38)))
                                                 have q48 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q47)
                                                 have q49 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q46 q48) 3
                                                 have q50 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q7 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                 let q51 := Tropic.Step.two q6
                                                 have q52 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q6 q17 7 q7 33 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q6 q38)
                                                 have q53 := Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.times _ _ _ _ q52 3)
                                                 have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q45) _ q53
                                                 have q57 := fun (q55 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q30 (Slot.t s)) (Slot.t_pos s)
                                                   (Tropic.Step.of_zero q6 (Slot.t s) true q55)
                                                 have q59 := Tropic.spot_intro q6 q17 10 (Slot.nu s) 33 rfl rfl
                                                 have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 28 _ 33 rfl rfl) _ _
                                                   (@Tropic.spot_intro q6 q17 29 _ 33 rfl rfl) _ _ q59 (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q14 _
                                                   (Tropic.spot_intro q6 q17 30 q14 33 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 14 q13 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 29 _ 33 rfl rfl) (@Tropic.Op.subRow q6 _ q13)))
                                                 have q62 := Tropic.spot_intro q6 q17 28 (Slot.nu s - Slot.nu t) 33 rfl rfl
                                                 have q64 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl)
                                                 have q65 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q64)
                                                 have q79 := Tropic.spot_intro q6 q17 16 (floorWide z) 33 rfl rfl
                                                 have q80 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (floorWide z) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                 have q81 := Tropic.spot_intro q6 q17 17 (Tropic.Step.cost q6 (floorWide z)) 33 rfl rfl
                                                 have q82 := Tropic.Mag.marked _ _ _ _ _ q81 (@Tropic.Mag.rightMark q6 q38 _ _ q47)
                                                 have q83 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (floorWide z) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                 have q84 := Tropic.Mag.weak _ _ _ q51 _ _ q79 _ _ q81 (Tropic.Step.cost_lb q6 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q83) (Tropic.Mag.twoMark q6 q38)
                                                 have q85 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q64) _ (Tropic.Mag.plus _ _ _ _ q82 _ q84)
                                                 have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) _ _ q79 q80 q27 _ q85 (@Tropic.checked q6 q17 _ 33 rfl rfl)
                                                 have q87 := Tropic.spot_intro q6 q17 18 (Scale.v (Params.d z)) 33 rfl rfl
                                                 have q88 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide z) (Scale.v (Params.d z)) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                 have q89 := Tropic.spot_intro q6 q17 19 (Tropic.Step.cost q6 (Scale.v (Params.d z))) 33 rfl rfl
                                                 have q90 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q38 _ _ (@Tropic.Mag.leftMark q6 q38 _ _ (@Tropic.Mag.rootMark q6 q38)))
                                                 have q91 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (Scale.v (Params.d z)) q8) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                                 have q92 := Tropic.Mag.weak _ _ _ q51 _ _ q87 _ _ q89 (Tropic.Step.cost_lb q6 (Scale.v (Params.d z))) (Tropic.Step.cmp_z _ _ _ _ q91) (Tropic.Mag.twoMark q6 q38)
                                                 have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q89 q90) _ q92
                                                 have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q64) _ q93
                                                 have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) _ _ q87 q88 q27 _ q94 (@Tropic.checked q6 q17 _ 33 rfl rfl)
                                                 have q97 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 20 q2.bar 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) (And.left q25) (Tropic.Step.cmp_z _ _ _ _ q26)
                                                   (@Tropic.Mag.rightMark q6 q38 _ _ (@Tropic.Mag.leftMark q6 q38 _ _ (@Tropic.Mag.rootMark q6 q38)))
                                                 have q98 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 20 q2.bar 33 rfl rfl) q26 q27 _ q97 (@Tropic.checked q6 q17 _ 33 rfl rfl)
                                                 have q99 := Tropic.spot_intro q6 q17 21 (Scale.v q2.h) 33 rfl rfl
                                                 have q100 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q17 22 _ 33 rfl rfl) (@Tropic.Mag.rightMark q6 q38 _ _ (@Tropic.Mag.rootMark q6 q38))
                                                 have q101 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q25))
                                                 have q102 := Tropic.Mag.weak _ _ _ q51 _ _ q99 _ _ (@Tropic.spot_intro q6 q17 22 _ 33 rfl rfl) (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q101)
                                                   (Tropic.Mag.twoMark q6 q38)
                                                 have q103 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q64) _ (Tropic.Mag.plus _ _ _ _ q100 _ q102)
                                                 have q104 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) _ _ q99 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q25))) q27 _ q103
                                                   (@Tropic.checked q6 q17 _ 33 rfl rfl)
                                                 have q106 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q47)
                                                 have q107 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q17 24 _ 33 rfl rfl) q106
                                                 have q108 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q3 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q25))
                                                 have q109 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q6 q17 23 q3 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 24 _ 33 rfl rfl) (Tropic.Step.cost_lb q6 q3)
                                                   (Tropic.Step.cmp_z _ _ _ _ q108) (Tropic.Mag.twoMark q6 q38)
                                                 have q110 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q64) _ (Tropic.Mag.plus _ _ _ _ q107 _ q109)
                                                 have q111 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 23 q3 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                   (@And.right _ _ q25))) q27 _ q110 (@Tropic.checked q6 q17 _ 33 rfl rfl)
                                                 have q116 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t t) q7)) (Tropic.Op.leSub q6 (Slot.t t) q7) (And.right (@And.right _ _ qi1))
                                                 have q117 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q18 q116
                                                 have q132 := Tropic.spot_intro q6 q17 25 (Tropic.Op.sub q6 q12 q7) 33 rfl rfl
                                                 have q133 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q12 q7)) (Tropic.Op.leSub q6 q12 q7) (And.left (@And.right _ _ qi1))
                                                 have q138 := fun (q136 : Tropic.Good q6 true true q12) => @Iff.mp (0 < HB.a (Slot.I t)) (¬Tropic.Good q6 true true (HB.a (Slot.I t))) (Tropic.Op.ltNot q6 q30 (HB.a (Slot.I t))) (HB.a_pos
                                                   (Slot.I t)) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q12 rfl _ _) q136)
                                                 have q140 := fun (q130 : ¬Tropic.Cmp q6 q51 q12 q7) => have q131 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 7 q7 33 rfl rfl) q130 :);
                                                   have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) q131 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25)))
                                                   (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q132 q133) :); have q135 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q12 _ (@Tropic.Lin.radd q6 q17 _ _
                                                   (@Tropic.spot_intro q6 q17 25 _ 33 rfl rfl) q7 _ (Tropic.spot_intro q6 q17 7 q7 33 rfl rfl) q12 _ (Tropic.spot_intro q6 q17 13 q12 33 rfl rfl) (@Tropic.Op.subRow q6 q12 q7))) _ q134 :);
                                                   (Tropic.Lin.finish q6 q17 true q12 true (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.spot_intro q6 q17 13 q12 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 33 25)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25))))) q135 0 (@Tropic.checked q6 q17 _ 33 rfl rfl) q138 :)
                                                 have q141 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 13 q12 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 7 q7 33 rfl rfl) (Classical.byContradiction q140) q43
                                                   (Tropic.Mag.twoMark q6 q38)
                                                 have q143 := Tropic.spot_intro q6 q17 26 (Slot.ell s - Slot.ell t) 33 rfl rfl
                                                 have q145 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ q143 q11 _ (Tropic.spot_intro q6 q17 11 q11 33 rfl rfl) q9 _
                                                   (@Tropic.spot_intro q6 q17 3 q9 33 rfl rfl) (@Tropic.Op.subRow q6 q9 q11))) _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 27 _ 33 rfl rfl) q9 _
                                                   (@Tropic.spot_intro q6 q17 3 q9 33 rfl rfl) q8 _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) (@Tropic.Op.subRow q6 q8 q9)))
                                                 have q150 := fun (q148 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q8 q9)) => @Iff.mp (q9 < 1) _ (Tropic.Op.ltNot q6 q9 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q9)
                                                   (@Tropic.Step.sign_cover q6 _ q148))
                                                 have q151 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q6 q17 27 _ 33 rfl rfl) (Classical.byContradiction q150)
                                                 have q157 := fun (q142 : ¬Tropic.Cmp q6 q51 q11 q8) => have q146 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) q142 :);
                                                   have q147 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q145) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) q146 :); have q154 := (fun
                                                   (q144 : ¬Tropic.Promo q6 false q11 (Slot.ell s - Slot.ell t)) => have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 26)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q143 q144)
                                                   (Tropic.Pack.spot (Nat.pow 33 27)) q151 :); (Tropic.Lin.finish q6 q17 true q11 true (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.spot_intro q6 q17 11 q11 33 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 26)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 27)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 26)) (Tropic.Pack.spot (Nat.pow 33 27))))
                                                   (Tropic.Lin.plus _ _ _ _ _ q147 _ q152) 0 (@Tropic.checked q6 q17 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q30 q11) (HB.ell_pos (Slot.I t))) :) :);
                                                   have q155 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q154) :); have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _ q143 _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl)
                                                   (@Iff.mp _ _ (@Iff.refl _) e) (Tropic.Step.cmp_link _ q51 _ _ q155 q35) _ (@Tropic.Mag.plus q6 q17 q3 _ (@Tropic.Mag.strong q6 q17 q3 q51 q8 _
                                                   (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) q11 _ (Tropic.spot_intro q6 q17 11 q11 33 rfl rfl) q142 q27) _ (@Tropic.Mag.weak q6 q17 q3 q51 q11 _
                                                   (Tropic.spot_intro q6 q17 11 q11 33 rfl rfl) _ _ q143 q155 q35 (@Tropic.Mag.twoMark q6 q3))) (@Tropic.checked q6 q17 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q156 :)
                                                 have q158 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 11 q11 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) (Classical.byContradiction q157) q35
                                                   (Tropic.Mag.twoMark q6 q38)
                                                 have q163 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))
                                                   (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) 1))) 33 rfl rfl
                                                 have q164 := @Iff.mp (0 < Slot.t t) (¬Tropic.Good q6 true true (Slot.t t)) (Tropic.Op.ltNot q6 q30 (Slot.t t)) (Slot.t_pos t)
                                                 have q166 := fun (q159 : ¬Tropic.Cmp q6 q51 (Slot.t t) q7) => have q160 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 7 q7 33 rfl rfl) q159 :);
                                                   have q161 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) q160 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))
                                                   (@Tropic.Lin.ofGood q6 q17 _ _ _ _ _ q18 q116) :); have q162 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ _ _ q19) _ q161 :);
                                                   (Tropic.Lin.finish q6 q17 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.spot_intro q6 q17 8 (Slot.t t) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) q162 0 q163 q164 :)
                                                 have q167 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 8 (Slot.t t) 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 7 q7 33 rfl rfl) (Classical.byContradiction q166) q32
                                                   (Tropic.Mag.twoMark q6 q38)
                                                 have q168 := Tropic.Mag.plus _ _ _ _ q141 _ (Tropic.Mag.plus _ _ _ _ q158 _ q167)
                                                 have q184 := Tropic.spot_intro q6 q17 29 (Slot.nu t) 33 rfl rfl
                                                 have q185 := Tropic.Lin.radd _ _ _ _ q62 _ _ q184 _ _ q59 (Tropic.Op.subRow q6 (Slot.nu s) (Slot.nu t))
                                                 have q186 := Tropic.Lin.rzPlus _ _ _ q185 _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 31 _ 33 rfl rfl) _ _ q59 _ _
                                                   (@Tropic.spot_intro q6 q17 32 _ 33 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _ (@Tropic.Lin.radd q6 q17 q14 _ (Tropic.spot_intro q6 q17 30 q14 33 rfl rfl) q13 _
                                                   (Tropic.spot_intro q6 q17 14 q13 33 rfl rfl) _ _ q184 (@Tropic.Op.subRow q6 _ q13)))
                                                 have q200 := Tropic.spot_intro q6 q17 32 (Slot.mu s / Slot.b s) 33 rfl rfl
                                                 have q204 := fun (q202 : ¬Tropic.Good q6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q30 (Slot.t s)) (Slot.t_pos s)
                                                   (Tropic.Step.sign_cover _ _ q202)
                                                 have q207 := fun (q205 : ¬Tropic.Good q6 true false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 q30 q9) (HB.ell_pos (Slot.I s))
                                                   (Tropic.Step.sign_cover _ _ q205)
                                                 have q208 := Tropic.Step.prod_sign q6 (Slot.t s) q9 q10 rfl false false (Classical.byContradiction q204) (Classical.byContradiction q207)
                                                 let q209 := Tropic.Op.inv q6 q15
                                                 have q211 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 33 _ 33 rfl rfl) _ _
                                                   (@Tropic.spot_intro q6 q17 34 _ 33 rfl rfl) q15 _ (Tropic.spot_intro q6 q17 35 q15 33 rfl rfl) (@Tropic.Op.subRow q6 q15 _)))
                                                 have q212 := Tropic.spot_intro q6 q17 34 (HB.a (Slot.I s)) 33 rfl rfl
                                                 have q213 := Tropic.Step.inv_good q6 (HB.a (Slot.I s)) ((Slot.a s)⁻¹) rfl true false
                                                 have q216 := fun (q214 : ¬Tropic.Good q6 true false (Slot.a s)⁻¹) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q6 true true (HB.a (Slot.I s))) (Tropic.Op.ltNot q6 q30 (HB.a (Slot.I s)))
                                                   (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ _ rfl _ _) (@Tropic.Step.sign_cover q6 _ q214))
                                                 have q217 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ q212 (Iff.mp q213 (Classical.byContradiction q216))
                                                 have q220 := fun (q218 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q15 (HB.a (Slot.I s)))) => Iff.mp (Tropic.Op.ltNot q6 (HB.a (Slot.I s)) q15) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                   (@Tropic.Op.leSub q6 q15 _) (@Tropic.Step.sign_cover q6 _ q218))
                                                 have q221 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q6 q17 33 _ 33 rfl rfl) (Classical.byContradiction q220)
                                                 have q222 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 34)) q217 (Tropic.Pack.spot (Nat.pow 33 33)) q221
                                                 have q224 := fun (q210 : ¬Tropic.Good q6 true false q15) => Tropic.Lin.finish q6 q17 true q15 false (Tropic.Pack.spot (Nat.pow 33 35)) (Tropic.spot_intro q6 q17 35 q15 33 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 33)) (Tropic.Pack.spot (Nat.pow 33 34))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 35))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 34)) (Tropic.Pack.spot (Nat.pow 33 33)))) (Tropic.Lin.plus _ _ _ _ _ q211 _ q222) 0
                                                   (@Tropic.checked q6 q17 _ 33 rfl rfl) q210
                                                 have q225 := Iff.mpr (Tropic.Step.inv_good q6 q15 q209 rfl true false) (Classical.byContradiction q224)
                                                 have q226 := Tropic.Step.prod_sign q6 q10 q209 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q6 q10 q15) false false q208 q225
                                                 have q227 := fun (q201 : Tropic.Promo q6 false q14 (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q201 q226
                                                 have q228 := Tropic.spot_intro q6 q17 31 (Tropic.Op.sub q6 (Slot.mu s / Slot.b s) (Slot.nu s)) 33 rfl rfl
                                                 have q229 := Tropic.Op.leSub q6 (Slot.mu s / Slot.b s) (Slot.nu s)
                                                 have q230 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.mu s / Slot.b s) (Slot.nu s))) q229 (And.left (Slot.nu_bounds s))
                                                 have q256 := fun (q254 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 q30 q9) (HB.ell_pos (Slot.I s))
                                                   (Tropic.Step.of_zero q6 q9 true q254)
                                                 have q257 := Tropic.Step.prod_nz q6 (Slot.t s) q9 q10 rfl q57 q256
                                                 have q258 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q17 2 (Slot.t s) 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 3 q9 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q6 q17 4 q10 33 rfl rfl) rfl q257
                                                 have q259 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 q10 33 rfl rfl) qi2 q27 (Tropic.Mag.rootMark q6 q3)
                                                 have q260 := Tropic.Mag.ofUnit _ _ q3 _ q258
                                                 have q261 := Tropic.Mag.plus _ _ _ _ q65 _ (Tropic.Mag.plus _ _ _ _ q260 _ q259)
                                                 have q262 := Tropic.spot_intro q6 q17 5 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 33 rfl rfl
                                                 have q264 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q17 36 2 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                                                 have q265 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 27 _ 33 rfl rfl) q9 _ (Tropic.spot_intro q6 q17 3 q9 33 rfl rfl) q8 _
                                                   (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) (@Tropic.Op.subRow q6 q8 q9))) 2
                                                 have q266 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 37 _ 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 36 2 33 rfl rfl) _ _
                                                   (@Tropic.spot_intro q6 q17 38 _ 33 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 39 _ 33 rfl rfl) _ _ q262 _ _
                                                   (@Tropic.spot_intro q6 q17 38 _ 33 rfl rfl) (@Tropic.Op.subRow q6 _ _))
                                                 have q267 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q264 _ q265) _ q266
                                                 have q268 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 27)) (@Tropic.Lin.ofGood q6 q17 _ q9 _ _ _ (@Tropic.spot_intro q6 q17 27 _ 33 rfl rfl) (Classical.byContradiction q150)) 2
                                                 have q269 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q267) _ q268
                                                 have q270 := Tropic.spot_intro q6 q17 37 (Tropic.Op.sub q6 (Scale.v ⊥) 2) 33 rfl rfl
                                                 have q271 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Scale.v_bot)
                                                 have q272 := Tropic.spot_intro q6 q17 39 (Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 33 rfl rfl
                                                 have q273 := Tropic.Op.eqSub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                                 have q274 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q273 rfl
                                                 have q275 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q272 (Tropic.Step.of_zero _ _ true q274)
                                                 have q279 := fun (q263 : ¬Tropic.Promo q6 true q9 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q276 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))
                                                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q262 q263) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 39))) q275 :); have q277 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 37))
                                                   (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q270 q271) _ q276 :); (Tropic.Lin.finish q6 q17 true q9 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q6 q17 3 q9 33 rfl rfl) (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 36)) 1)
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 27)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                              (Nat.pow 33 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 37))
                                                                                                              (Tropic.Pack.spot (Nat.pow 33 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 38))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.spot (Nat.pow 33 39)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 38))))))
                                                                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 27)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 37)) (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 39))))))
                                                                                                              (Tropic.Lin.plus _ _ _ _ _ q269 _ q277) 1 (@Tropic.checked q6 q17 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q30 q9)
                                                   (HB.ell_pos (Slot.I s))) :)
                                                 have q280 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q279)
                                                 have q281 := Tropic.Mag.weak _ _ _ q51 _ _ q262 _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                                   (Tropic.Step.cmp_link _ q51 _ _ q280 q256) (Tropic.Mag.twoMark q6 q3)
                                                 have q283 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q8 (Slot.t s - Slot.t t)) (@Iff.refl _) d
                                                 have q284 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot
                                                   (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))))
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 3)))))))) 33 rfl rfl
                                                 have q286 := fun (q1 : ¬Grow q3 (Slot.t s * Slot.nu s) 1) => have q39 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q17 _ _ (@Tropic.Mag.ofMul q6 q17 _ _ (Tropic.spot_intro q6 q17 2
                                                   (Slot.t s) 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 10 _ 33 rfl rfl) _ _ q24 rfl (@Tropic.Step.cmp_z q6 q3 _ q8 q1))) _ (Tropic.Mag.ofUnit _ _ q38 _ q37) :); have q69 := (fun
                                                   (q66 : Tropic.Good q6 false false (Slot.nu s)) => have q67 := (Tropic.Step.prod_right q6 (Slot.t s) (Slot.nu s) (Slot.t s * Slot.nu s) rfl q66 :); (Tropic.Step.cmp_z q6 q3
                                                   (Slot.t s * Slot.nu s) q8 q1 q67 :) :); have q126 := (fun (q63 : Tropic.Cmp q6 q51 (Slot.nu s) (Slot.nu s - Slot.nu t)) => have q70 := (Tropic.Mag.strong _ _ q3 _ _ _ q62 _ _
                                                   (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) n) (Tropic.Step.cmp_link _ _ _ _ q63 q69) :); have q71 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q17 q3 _
                                                   (@Tropic.Mag.ofMul q6 q17 _ _ (Tropic.spot_intro q6 q17 2 (Slot.t s) 33 rfl rfl) _ _ q59 _ _ q24 rfl (@Tropic.Step.cmp_z q6 q3 _ q8 q1))) _ q70 :);
                                                   have q74 := (Tropic.Mag.strong _ _ q38 _ _ _ q62 _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) n) (Tropic.Step.cmp_link _ _ _ _ q63 q69) :);
                                                   have q75 := (Tropic.Mag.plus _ _ _ _ q74 _ (Tropic.Mag.marked _ _ _ _ _ q46 q48) :); have q76 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q17 q38 _ (@Tropic.Mag.ofMul q6 q17 _ _
                                                   (Tropic.spot_intro q6 q17 2 (Slot.t s) 33 rfl rfl) _ _ q59 _ _ q24 rfl (@Tropic.Step.cmp_z q6 q3 _ q8 q1))) _ q75 :); have q113 := (fun (q73 : Tropic.Promo q6 true (Slot.t s) q7) =>
                                                   have q77 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q6 q17 q38 _ (@Tropic.Mag.weak q6 q17 q38 q51 _ _ (Tropic.spot_intro q6 q17 2 (Slot.t s) 33 rfl rfl) q7 _
                                                   (Tropic.spot_intro q6 q17 7 q7 33 rfl rfl) (@Tropic.Step.promo_cmp q6 _ q7 _ q73) q57 (Tropic.Mag.twoMark q6 q38)) _ (@Tropic.Mag.weak q6 q17 q38 q51 _ _ q59 _ _ q62 q63 q69
                                                   (Tropic.Mag.twoMark q6 q38))) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) _ _ q24 q1 q27 _ (Tropic.Mag.plus _ _ _ _ q76 _ q77)
                                                   (@Tropic.checked q6 q17 _ 33 rfl rfl) :); have q96 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q78 q86) q95 :); have q105 := (Tropic.Mag.joinOut _ _ _ _
                                                   (Tropic.Mag.joinOut _ _ _ _ q96 q98) q104 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q105 q111) :) :); have q114 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                   (Tropic.spot_intro q6 q17 7 q7 33 rfl rfl) q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) q114 :); have q120 := (fun
                                                   (q72 : ¬Tropic.Promo q6 true (Slot.t s) (Slot.t s - Slot.t t)) => have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) q117 (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q72) :); (Tropic.Lin.finish q6 q17 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 33 2))
                                                   (Tropic.spot_intro q6 q17 2 (Slot.t s) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
                                                   (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot
                                                   (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) (Tropic.Lin.plus _ _ _ _ _ q115 _ q118) 0 (@Tropic.checked q6 q17 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q30
                                                   (Slot.t s)) (Slot.t_pos s)) :) :); have q121 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q120) :); have q122 := (Tropic.Mag.strong _ _ q3 _ _ _ q20 _ _
                                                   (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) d) (Tropic.Step.cmp_link _ q51 _ _ q121 q57) :); have q123 := (Tropic.Mag.plus _ _ _ _ q122 _
                                                   (@Tropic.Mag.plus q6 q17 q3 _ (@Tropic.Mag.weak q6 q17 q3 q51 _ _ (Tropic.spot_intro q6 q17 2 (Slot.t s) 33 rfl rfl) _ _ q20 q121 q57 (@Tropic.Mag.twoMark q6 q3)) _
                                                   (@Tropic.Mag.weak q6 q17 q3 q51 _ _ q59 _ _ q62 q63 q69 (@Tropic.Mag.twoMark q6 q3))) :); have q124 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q65 _ q71) _ q123 :);
                                                   have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) _ _ q24 q1 q27 _ q124 (@Tropic.checked q6 q17 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q125 :) :);
                                                   have q127 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q62 q126 :); have q128 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false (Slot.nu s) _ q61) (Tropic.Pack.spot
                                                   (Nat.pow 33 28)) q127 :); have q247 := (fun (q23 : Tropic.Promo q6 true (Slot.t s) q7) => have q58 := (Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q6 q17 2 (Slot.t s) 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q6 q17 7 q7 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q23) q57 (Tropic.Mag.twoMark q6 q38) :); have q175 := (fun (q129 : Tropic.Cmp q6 q51 (Slot.nu s) q13) =>
                                                   have q169 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q17 q38 _ q58 _ (@Tropic.Mag.weak q6 q17 q38 q51 _ _ q59 q13 _ (Tropic.spot_intro q6 q17 14 q13 33 rfl rfl) q129 q69
                                                   (Tropic.Mag.twoMark q6 q38))) _ q168 :); have q170 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q54) _ q169 :); have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) _ _ q24 q1 q27 _ q170 (@Tropic.checked q6 q17 _ 33 rfl rfl) :); have q172 := (Tropic.Mag.joinOut _ _ _ _
                                                   (Tropic.Mag.joinOut _ _ _ _ q171 q86) q95 :); have q173 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q172 q98) q104 :); (Tropic.Mag.finish _ _
                                                   (Tropic.Mag.joinOut _ _ _ _ q173 q111) :) :); have q176 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 14 q13 33 rfl rfl) q175 :); have q180 := (fun
                                                   (q60 : ¬Tropic.Cmp q6 q51 (Slot.nu s) q14) => have q177 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 30 q14 33 rfl rfl) q60 :);
                                                   have q178 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 14)) q176 (Tropic.Pack.spot (Nat.pow 33 30)) q177 :); (Tropic.Lin.finish q6 q17 false (Slot.nu s) false (Tropic.Pack.spot
                                                   (Nat.pow 33 10)) q59 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 28)) (Tropic.Pack.spot
                                                   (Nat.pow 33 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 30)) (Tropic.Pack.spot
                                                   (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 29)))))) (Tropic.Pack.spot (Nat.pow 33 28))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot
                                                   (Nat.pow 33 30)))) (Tropic.Lin.plus _ _ _ _ _ q128 _ q178) 0 (@Tropic.checked q6 q17 _ 33 rfl rfl) q69 :) :); have q181 := (Tropic.Mag.weak _ _ _ _ _ _ q59 _ _
                                                   (Tropic.spot_intro q6 q17 30 q14 33 rfl rfl) (Classical.byContradiction q180) q69 (Tropic.Mag.twoMark q6 q38) :); have q182 := (Tropic.Mag.plus _ _ _ _ q58 _
                                                   (Tropic.Mag.plus _ _ _ _ q181 _ q141) :); have q188 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q180) q69 :); have q198 := (fun (q187 : Tropic.Promo q6 true q14
                                                   (Slot.nu s - Slot.nu t)) => have q189 := (Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q187) q188 :); have q190 := (Tropic.Mag.strong _ _ q38 _ _ _ q62 _ _
                                                   (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) n) q189 :); have q191 := (Tropic.Mag.plus _ _ _ _ q190 _ (Tropic.Mag.marked _ _ _ _ _ q46 q48) :);
                                                   have q192 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q17 q38 _ (@Tropic.Mag.ofMul q6 q17 _ _ (Tropic.spot_intro q6 q17 2 (Slot.t s) 33 rfl rfl) _ _ q59 _ _ q24 rfl
                                                   (@Tropic.Step.cmp_z q6 q3 _ q8 q1))) _ q191 :); have q193 := (Tropic.Mag.plus _ _ _ _ q192 _ (@Tropic.Mag.plus q6 q17 q38 _ (@Tropic.Mag.plus q6 q17 q38 _ q52 _ q58) _
                                                   (@Tropic.Mag.plus q6 q17 q38 _ q181 _ (@Tropic.Mag.weak q6 q17 q38 q51 q14 _ (Tropic.spot_intro q6 q17 30 q14 33 rfl rfl) _ _ q62 (Tropic.Step.promo_cmp _ _ _ _ q187) q188
                                                   (Tropic.Mag.twoMark q6 q38)))) :); have q194 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) _ _ q24 q1 q27 _ q193 (@Tropic.checked q6 q17 _ 33 rfl rfl) :);
                                                   have q195 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q194 q86) q95 :); have q196 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q195 q98) q104 :);
                                                   (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q196 q111) :) :); have q199 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q186) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 28))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q62 q198) :); have q237 := (fun (q234 : Tropic.Good q6 true false q14) => have q235 := (Tropic.Step.sign_zero _ _ q234 (@Iff.mp _ _
                                                   (@Tropic.Op.leSub q6 _ q13) (@And.right _ _ (@Slot.nu_bounds t))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q180) q69 q235 :) :); have q239 := (fun
                                                   (q183 : ¬Tropic.Cmp q6 q51 q14 q13) => have q231 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 14 q13 33 rfl rfl) q183 :); have q232 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q228 q230) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) q231 :);
                                                   have q233 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 32)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q200 q227) _ q232 :); (Tropic.Lin.finish q6 q17 true q14 false (Tropic.Pack.spot
                                                   (Nat.pow 33 30)) (Tropic.spot_intro q6 q17 30 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 28))
                                                   (Tropic.Pack.spot (Nat.pow 33 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 31))
                                                   (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 30)) (Tropic.Pack.spot
                                                   (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 29)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 32))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))))) (Tropic.Lin.plus _ _ _ _ _ q199 _ q233) 0
                                                   (@Tropic.checked q6 q17 _ 33 rfl rfl) q237 :) :); have q240 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 30 q14 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 14 q13 33 rfl rfl)
                                                   (Classical.byContradiction q239) q188 (Tropic.Mag.twoMark q6 q38) :); have q241 := (Tropic.Mag.plus _ _ _ _ q158 _ (Tropic.Mag.plus _ _ _ _ q167 _ q240) :);
                                                   have q242 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q54) _ (Tropic.Mag.plus _ _ _ _ q182 _ q241) :); have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) _ _ q24 q1 q27 _ q242 (@Tropic.checked q6 q17 _ 33 rfl rfl) :); have q244 := (Tropic.Mag.joinOut _ _ _ _
                                                   (Tropic.Mag.joinOut _ _ _ _ q243 q86) q95 :); have q245 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q244 q98) q104 :); (Tropic.Mag.finish _ _
                                                   (Tropic.Mag.joinOut _ _ _ _ q245 q111) :) :); have q248 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 7 q7 33 rfl rfl) q247 :); have q249 := (Tropic.Lin.plus _ _ _ _ _ q22
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) q248 :); have q252 := (fun (q4 : ¬Tropic.Promo q6 true (Slot.t s) (Slot.t s - Slot.t t)) => have q250 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) q117 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q4) :); (Tropic.Lin.finish q6 q17 true
                                                   (Slot.t s) true (Tropic.Pack.spot (Nat.pow 33 2)) (@Tropic.spot_intro q6 _ 2 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) (Tropic.Lin.plus _ _ _ _ _ q249 _ q250) 0 (@Tropic.checked q6 q17 _ 33 rfl rfl)
                                                   (@Iff.mp _ _ (Tropic.Op.ltNot q6 q30 (Slot.t s)) (Slot.t_pos s)) :) :); have q253 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q252) :);
                                                   have q282 := (Tropic.Mag.plus _ _ _ _ q281 _ (@Tropic.Mag.plus q6 q17 q3 _ (@Tropic.Mag.weak q6 q17 q3 q51 _ _ (Tropic.spot_intro q6 q17 2 (Slot.t s) 33 rfl rfl) _ _ q20 q253 q57
                                                   (Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q17 q3 q51 q9 _ (Tropic.spot_intro q6 q17 3 q9 33 rfl rfl) _ _ q262 q280 q256 (Tropic.Mag.twoMark q6 q3))) :);
                                                   have q285 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) q283 (Tropic.Step.cmp_link _ q51 _ _ q253 q57) _
                                                   (Tropic.Mag.plus _ _ _ _ q261 _ q282) q284 :); (Tropic.Mag.finish _ _ q285 :)
                                                 exact Classical.byContradiction q286)) mod_s

theorem meet : ∃ u : Slot, u ≤ s ∧ u ≤ t ∧ z.Peer s u := by
  have q : s.ell * s.a ≤ s.b - s.a := by
    (suffices q0 : ∀ {s : Stamp}, Band.ell s.toBand * s.a ≤ s.b - s.a from (by
        set_option backward.isDefEq.respectTransparency false in
        have q4 := @instMulHy._proof_1 ℝ Real.instMul (Slot.ell s) (Slot.a s)
        have q13 := @instSubHy._proof_1 ℝ Real.instSub (Slot.b s) (Slot.a s)
        have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q2 i).toBand)
          (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I s)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.ell s) _ (fun i => Band.ell
          (q2 i).toBand) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.a s) _ (fun i =>
          (q2 i).a) q9 q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.ell s * Slot.a s) _ (fun i => Band.ell (q2 i).toBand * (q2 i).a) (@Transfer.Prog.models_empty q1)
          (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q11) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q7 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.b s) _ (fun i => (q2 i).b)
          (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.a s) _ (fun i => (q2 i).a) q15 q10 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (Slot.b s - Slot.a s) _ (fun i => (q2 i).b - (q2 i).a) q12 (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q16) :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); have q20 := (Transfer.finish _ _ q18 (fun
          (q19 : ShelfModel.Sample) => @q0 (q2 q19)) :); (Transfer.doneBase q1 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q21 :)
        exact Transfer.doneClose _ _ q23); clear s h meet; intro s)
    rw [← le_div_iff₀ s.pos, sub_div,div_self s.pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos s.pos' s.pos)
  have p : max s.a t.a < min s.b t.b := by
    cases h
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 qqi3 qqi4 qqi5 qqi6
     let qq2 := max (Slot.a s) (Slot.a t)
     let qq3 := min (Slot.b s) (Slot.b t)
     have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
     let qq7 := HB.a (Slot.I s)
     let qq8 := Tropic.Op.sub qq6 qq2 qq7
     let qq9 := Slot.a s - Slot.a t
     let qq10 := Tropic.Step.one qq6
     let qq11 := HB.ell (Slot.I s)
     let qq12 := Slot.ell s * Slot.a s
     let qq13 := (Slot.a s)⁻¹
     let qq14 := Slot.b s - Slot.b t
     let qq15 := slotCap z
     let qq16 := Tropic.Op.sub qq6 (HB.b (Slot.I s)) qq15
     let qq17 := z.toSettings
     let qq18 := Scale.v qq17.G
     let qq19 := Tropic.Op.sub qq6 (HB.b (Slot.I s)) qq3
     let qq20 := Tropic.Op.sub qq6 (HB.b (Slot.I t)) qq3
     have qq21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq22 : (Tropic.Basis qq6) := { base := 43, env := Tropic.fork qq6 19 (Tropic.fork qq6 9 (Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq9) fun h => qq10) (Tropic.fork qq6 2 (fun h => qq11) (Tropic.fork qq6 3
                                          (fun h => qq7) fun h => qq12))) (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => qq13) fun h => Slot.t s) (Tropic.fork qq6 7 (fun h => Slot.t s * Slot.ell s) (Tropic.fork qq6 8 (fun h => qq14)
                                          fun h => Tropic.Step.cost qq6 qq15)))) (Tropic.fork qq6 14 (Tropic.fork qq6 11 (Tropic.fork qq6 10 (fun h => qq15) fun h => qq16) (Tropic.fork qq6 12 (fun h => qq8) (Tropic.fork qq6 13 (fun h =>
                                          floorWide z) fun h => Tropic.Step.cost qq6 (floorWide z)))) (Tropic.fork qq6 16 (Tropic.fork qq6 15 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost qq6 (Scale.v (d z))) (Tropic.fork qq6 17
                                          (fun h => qq17.bar) (Tropic.fork qq6 18 (fun h => Scale.v qq17.h) fun h => Tropic.Step.cost qq6 (Scale.v qq17.h)))))) (Tropic.fork qq6 29 (Tropic.fork qq6 24 (Tropic.fork qq6 21 (Tropic.fork qq6 20
       (fun h => qq18) fun h => Tropic.Step.cost qq6 qq18) (Tropic.fork qq6 22 (fun h => qq2) (Tropic.fork qq6 23 (fun h => Tropic.Op.sub qq6 qq2 (HB.a (Slot.I t))) fun h => HB.a (Slot.I t)))) (Tropic.fork qq6 26 (Tropic.fork qq6 25
       (fun h => qq19) fun h => qq3) (Tropic.fork qq6 27 (fun h => HB.b (Slot.I s)) (Tropic.fork qq6 28 (fun h => Tropic.Op.sub qq6 qq3 qq2) fun h => Slot.b s - Slot.a s)))) (Tropic.fork qq6 34 (Tropic.fork qq6 31 (Tropic.fork qq6 30
       (fun h => Tropic.Op.sub qq6 qq12 (Slot.b s - Slot.a s)) fun h => qq20) (Tropic.fork qq6 32 (fun h => HB.b (Slot.I t)) (Tropic.fork qq6 33 (fun h => Tropic.Op.sub qq6 qq13 qq15) fun h => 2 * Slot.a s))) (Tropic.fork qq6 36
       (Tropic.fork qq6 35 (fun h => Tropic.Op.sub qq6 (HB.b (Slot.I s)) (2 * Slot.a s)) fun h => Tropic.Op.sub qq6 (Slot.t t) qq15) (Tropic.fork qq6 37 (fun h => Slot.t t) (Tropic.fork qq6 38 (fun h => Slot.t s - Slot.t t) fun h =>
       Tropic.Op.sub qq6 (HB.b (Slot.I t)) (HB.a (Slot.I t))))))) }
     have qq23 := Tropic.spot_intro qq6 qq22 23 (Tropic.Op.sub qq6 qq2 (HB.a (Slot.I t))) 43 rfl rfl
     have qq24 := Tropic.spot_intro qq6 qq22 24 (HB.a (Slot.I t)) 43 rfl rfl
     have qq25 := Tropic.Lin.radd _ _ _ _ qq23 _ _ qq24 _ _ (Tropic.spot_intro qq6 qq22 22 qq2 43 rfl rfl) (Tropic.Op.subRow qq6 qq2 (HB.a (Slot.I t)))
     have qq26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) _ _ qq24 _ _ (Tropic.spot_intro qq6 qq22 3 qq7 43 rfl rfl) (Tropic.Op.subRow qq6 qq7 (HB.a (Slot.I t)))
     have qq27 := Tropic.Lin.rzPlus _ _ _ qq25 _ (Tropic.Lin.rzNeg _ _ _ qq26)
     have qq28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 _ _ (@Tropic.Lin.radd qq6 _ qq8 _ (@Tropic.spot_intro qq6 _ 12 qq8 43 rfl rfl) qq7 _ (@Tropic.spot_intro qq6 _ 3 qq7 43 rfl rfl) qq2 _
       (@Tropic.spot_intro qq6 _ 22 qq2 43 rfl rfl) (@Tropic.Op.subRow qq6 qq2 qq7))) _ qq27
     let qq30 := Tropic.Step.two qq6
     have qq32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 _ _ (@Tropic.spot_intro qq6 qq22 29 _ 43 rfl rfl) qq7 _ (Tropic.spot_intro qq6 qq22 3 qq7 43 rfl rfl) _ _
       (@Tropic.spot_intro qq6 qq22 27 _ 43 rfl rfl) (@Tropic.Op.subRow qq6 _ qq7))) _ (@Tropic.Lin.radd qq6 qq22 _ _ (@Tropic.spot_intro qq6 qq22 30 _ 43 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq22 29 _ 43 rfl rfl) qq12 _
       (Tropic.spot_intro qq6 qq22 4 qq12 43 rfl rfl) (@Tropic.Op.subRow qq6 qq12 _))
     have qq33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 qq22 _ _ (@Tropic.spot_intro qq6 qq22 28 _ 43 rfl rfl) qq2 _ (Tropic.spot_intro qq6 qq22 22 qq2 43 rfl rfl) qq3 _ (@Tropic.spot_intro qq6 qq22 26 qq3 43 rfl rfl)
       (@Tropic.Op.subRow qq6 qq3 qq2)) _ qq32
     have qq34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 qq8 _ (@Tropic.spot_intro qq6 qq22 12 qq8 43 rfl rfl) qq7 _ (Tropic.spot_intro qq6 qq22 3 qq7 43 rfl rfl) qq2 _
       (Tropic.spot_intro qq6 qq22 22 qq2 43 rfl rfl) (@Tropic.Op.subRow qq6 qq2 qq7)) _ (@Tropic.Lin.radd qq6 qq22 qq19 _ (@Tropic.spot_intro qq6 qq22 25 qq19 43 rfl rfl) qq3 _ (@Tropic.spot_intro qq6 qq22 26 qq3 43 rfl rfl) _ _
       (@Tropic.spot_intro qq6 qq22 27 _ 43 rfl rfl) (@Tropic.Op.subRow qq6 _ qq3))) _ qq33
     have qq43 := Tropic.spot_intro qq6 qq22 30 (Tropic.Op.sub qq6 qq12 (Slot.b s - Slot.a s)) 43 rfl rfl
     have qq44 := @Iff.mp _ (Tropic.Good qq6 true true (Tropic.Op.sub qq6 qq12 (Slot.b s - Slot.a s))) (Tropic.Op.leSub qq6 qq12 (Slot.b s - Slot.a s)) q
     let qq49 := Tropic.Step.zero qq6
     have qq51 := fun (qq48 : Tropic.Good qq6 false false qq11) => @Iff.mp (0 < qq11) (¬Tropic.Good qq6 true true qq11) (Tropic.Op.ltNot qq6 qq49 qq11) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero qq6 qq11 true qq48)
     have qq53 := Tropic.Step.inv_good qq6 qq7 qq13 rfl false false
     have qq57 := fun (qq52 : Tropic.Good qq6 false false qq7) => have qq54 := (Tropic.Step.of_zero qq6 qq13 true (Iff.mpr qq53 qq52) :); have qq55 := (Iff.mp (Tropic.Step.inv_good qq6 qq7 qq13 rfl true true) qq54 :);
       (@Iff.mp (0 < qq7) (¬Tropic.Good qq6 true true qq7) (Tropic.Op.ltNot qq6 qq49 qq7) (HB.a_pos (Slot.I s)) qq55 :)
     have qq60 := fun (qq58 : ¬Tropic.Good qq6 true false qq11) => @Iff.mp (0 < qq11) (¬Tropic.Good qq6 true true qq11) (Tropic.Op.ltNot qq6 qq49 qq11) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ qq58)
     have qq63 := fun (qq61 : ¬Tropic.Good qq6 true false qq13) => @Iff.mp (0 < qq7) (¬Tropic.Good qq6 true true qq7) (Tropic.Op.ltNot qq6 qq49 qq7) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good qq6 qq7 qq13 rfl true true)
       (@Tropic.Step.sign_cover qq6 qq13 qq61))
     have qq64 := Iff.mp (Tropic.Step.inv_good qq6 qq7 qq13 rfl true false) (Classical.byContradiction qq63)
     have qq65 := Tropic.Step.prod_sign qq6 qq11 qq7 qq12 rfl false false (Classical.byContradiction qq60) qq64
     have qq67 := fun (qq47 : Tropic.Good qq6 true true qq12) => Tropic.Step.prod_nz qq6 qq11 qq7 qq12 rfl qq51 qq57 (Tropic.Step.sign_zero _ _ qq65 qq47)
     have qq70 := Tropic.Step.prod_nz qq6 qq11 qq7 qq12 rfl qq51 qq57
     have qq71 := Tropic.Op.minX qq6 (HB.b (Slot.I s)) (HB.b (Slot.I t))
     have qq73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 qq19 _ (Tropic.spot_intro qq6 qq22 25 qq19 43 rfl rfl) qq3 _ (@Tropic.spot_intro qq6 qq22 26 qq3 43 rfl rfl) _ _
       (@Tropic.spot_intro qq6 qq22 27 _ 43 rfl rfl) (@Tropic.Op.subRow qq6 _ qq3))) _ (@Tropic.Lin.rzPlus qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 qq20 _ (@Tropic.spot_intro qq6 qq22 31 qq20 43 rfl rfl) qq3 _
       (@Tropic.spot_intro qq6 qq22 26 qq3 43 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq22 32 _ 43 rfl rfl) (@Tropic.Op.subRow qq6 _ qq3)) _ (@Tropic.Lin.radd qq6 qq22 qq14 _ (@Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) _ _
       (@Tropic.spot_intro qq6 qq22 32 _ 43 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq22 27 _ 43 rfl rfl) (@Tropic.Op.subRow qq6 _ _)))
     have qq79 := Tropic.spot_intro qq6 qq22 27 (HB.b (Slot.I s)) 43 rfl rfl
     have qq80 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq22 11 qq16 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) _ _ qq79 (Tropic.Op.subRow qq6 (HB.b (Slot.I s)) qq15)
     have qq81 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 qq14 _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq22 32 _ 43 rfl rfl) _ _ qq79
       (@Tropic.Op.subRow qq6 _ _))) 2
     have qq82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq6 qq22 _ qq26 2) _ qq81
     have qq83 := Tropic.spot_intro qq6 qq22 34 (2 * Slot.a s) 43 rfl rfl
     have qq84 := Tropic.Op.scaleMul qq6 2 qq7 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow qq6 2)
     have qq85 := Tropic.Lin.rscale _ _ _ _ qq83 _ _ (Tropic.spot_intro qq6 qq22 3 qq7 43 rfl rfl) _ _ qq84
     have qq86 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 _ _ (@Tropic.spot_intro qq6 qq22 39 _ 43 rfl rfl) _ _ qq24 _ _ (@Tropic.spot_intro qq6 qq22 32 _ 43 rfl rfl) (@Tropic.Op.subRow qq6 _ _))) 2
     have qq87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 qq22 _ _ (@Tropic.spot_intro qq6 qq22 35 _ 43 rfl rfl) _ _ qq83 _ _ qq79 (@Tropic.Op.subRow qq6 _ _)) _ qq86
     have qq88 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq85) _ qq87
     have qq89 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq80 _ qq82) _ qq88
     have qq92 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq22 12 qq8 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 3 qq7 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 22 qq2 43 rfl rfl) (Tropic.Op.subRow qq6 qq2 qq7)
     have qq93 := Tropic.Lin.rzPlus _ _ _ qq92 _ (@Tropic.Lin.rzPlus qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 qq20 _ (Tropic.spot_intro qq6 qq22 31 qq20 43 rfl rfl) qq3 _ (@Tropic.spot_intro qq6 qq22 26 qq3 43 rfl rfl) _ _
       (@Tropic.spot_intro qq6 qq22 32 _ 43 rfl rfl) (@Tropic.Op.subRow qq6 _ qq3)) _ (@Tropic.Lin.radd qq6 qq22 _ _ (@Tropic.spot_intro qq6 qq22 28 _ 43 rfl rfl) qq2 _ (Tropic.spot_intro qq6 qq22 22 qq2 43 rfl rfl) qq3 _
       (@Tropic.spot_intro qq6 qq22 26 qq3 43 rfl rfl) (@Tropic.Op.subRow qq6 qq3 qq2)))
     have qq94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 _ _ (@Tropic.spot_intro qq6 qq22 29 _ 43 rfl rfl) qq7 _ (Tropic.spot_intro qq6 qq22 3 qq7 43 rfl rfl) _ _ qq79
       (@Tropic.Op.subRow qq6 _ qq7))) _ (@Tropic.Lin.rzPlus qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 _ _ qq43 _ _ (@Tropic.spot_intro qq6 qq22 29 _ 43 rfl rfl) qq12 _ (Tropic.spot_intro qq6 qq22 4 qq12 43 rfl rfl)
       (@Tropic.Op.subRow qq6 qq12 _)) _ (@Tropic.Lin.radd qq6 qq22 qq14 _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq22 32 _ 43 rfl rfl) _ _ qq79 (@Tropic.Op.subRow qq6 _ _)))
     have qq95 := Tropic.Lin.ofZero _ _ true qq12 _ (Tropic.Lin.rzPlus _ _ _ qq93 _ qq94)
     let qq107 := Scale.v qq17.r
     let qq108 := Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 (Tropic.Mag.join qq6 qq18 qq15) (floorWide z)) (Scale.v (d z))) qq107) (Scale.v qq17.h)
     have qq109 := Tropic.Mag.ofUnit _ _ qq108 _ (@Tropic.Mag.negUnit qq6 qq22 _ (@Tropic.Mag.ofMul qq6 qq22 qq11 _ (@Tropic.spot_intro qq6 qq22 2 qq11 43 rfl rfl) qq7 _ (Tropic.spot_intro qq6 qq22 3 qq7 43 rfl rfl) qq12 _
       (Tropic.spot_intro qq6 qq22 4 qq12 43 rfl rfl) rfl qq70))
     have qq110 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq6 qq22 3 qq7 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 5 qq13 43 rfl rfl) rfl qq57
     have qq111 := Tropic.Mag.plus _ _ _ _ qq109 _ (Tropic.Mag.ofUnit _ _ qq108 _ qq110)
     have qq112 := Tropic.spot_intro qq6 qq22 6 (Slot.t s) 43 rfl rfl
     have qq113 := Tropic.spot_intro qq6 qq22 7 (Slot.t s * Slot.ell s) 43 rfl rfl
     have qq116 := fun (qq114 : Tropic.Good qq6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq6 true true (Slot.t s)) (Tropic.Op.ltNot qq6 qq49 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero qq6 (Slot.t s) true qq114)
     have qq117 := Tropic.Step.prod_nz qq6 (Slot.t s) qq11 (Slot.t s * Slot.ell s) rfl qq116 qq51
     have qq118 := Tropic.Mag.ofMul _ _ _ _ qq112 _ _ (Tropic.spot_intro qq6 qq22 2 qq11 43 rfl rfl) _ _ qq113 rfl qq117
     have qq119 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v (d z)) qq17.bar qq10) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
     have qq120 := Tropic.Step.cmp_link qq6 qq107 qq17.bar qq10 (@And.right _ _ (@Settings.on_r qq17)) (Tropic.Step.cmp_z _ _ _ _ qq119)
     have qq121 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark qq6 qq108 _ qq107 (@Tropic.Mag.leftMark qq6 qq108 _ _ (@Tropic.Mag.rootMark qq6 qq108)))
     have qq122 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq121)
     have qq123 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) _ _ qq113 qqi3 qq120 qq122
     have qq124 := Tropic.spot_intro qq6 qq22 9 (Tropic.Step.cost qq6 qq15) 43 rfl rfl
     have qq125 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq121)
     have qq126 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq124 qq125) 2
     have qq127 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq108 _ qq118) _ (Tropic.Mag.plus _ _ _ _ qq123 _ qq126)
     have qq128 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v qq17.u) qq15 qq10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
     have qq129 := Tropic.Mag.weak _ _ _ qq30 _ _ (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) _ _ qq124 (Tropic.Step.cost_lb qq6 qq15) (Tropic.Step.cmp_z _ _ _ _ qq128) (Tropic.Mag.twoMark qq6 qq108)
     have qq131 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq6 qq22 _ (@Tropic.Lin.rzNeg qq6 qq22 _ qq80) _ (@Tropic.Lin.radd qq6 qq22 _ _ (@Tropic.spot_intro qq6 qq22 33 _ 43 rfl rfl) qq15 _
       (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) qq13 _ (Tropic.spot_intro qq6 qq22 5 qq13 43 rfl rfl) (@Tropic.Op.subRow qq6 qq13 qq15))) _ (@Tropic.Lin.rzPlus qq6 qq22 _ (Tropic.Lin.rzNeg _ _ _ qq85) _ (@Tropic.Lin.radd qq6 qq22 _ _
       (@Tropic.spot_intro qq6 qq22 35 _ 43 rfl rfl) _ _ qq83 _ _ qq79 (@Tropic.Op.subRow qq6 _ _)))
     have qq148 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl)
     have qq149 := Tropic.Mag.ofUnit _ _ qq18 _ (Tropic.Mag.negUnit _ _ _ qq148)
     have qq150 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit qq6 qq22 qq18 _ (@Tropic.Mag.negUnit qq6 qq22 _ (@Tropic.Mag.ofMul qq6 qq22 qq11 _ (Tropic.spot_intro qq6 qq22 2 qq11 43 rfl rfl) qq7 _
       (Tropic.spot_intro qq6 qq22 3 qq7 43 rfl rfl) qq12 _ (Tropic.spot_intro qq6 qq22 4 qq12 43 rfl rfl) rfl qq70))) 2
     have qq151 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq149 2) _ qq150
     have qq152 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq6 qq22 qq18 _ (@Tropic.Mag.ofUnit qq6 qq22 qq18 _ qq118) 2) _ (@Tropic.Mag.times qq6 qq22 qq18 _ (@Tropic.Mag.weak qq6 qq22 qq18 qq18 qq10 _
       (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) _ _ qq113 qqi3 qq120 (@Tropic.Mag.rootMark qq6 qq18)) 2)
     have qq153 := Tropic.Mag.ofUnit _ _ qq18 _ qq110
     have qq154 := Tropic.Mag.plus _ _ _ _ qq151 _ (Tropic.Mag.plus _ _ _ _ qq153 _ qq152)
     have qq156 := Tropic.spot_intro qq6 qq22 38 (Slot.t s - Slot.t t) 43 rfl rfl
     have qq158 := Tropic.Lin.ofZero _ _ true (Slot.t s) _ (@Tropic.Lin.rzPlus qq6 qq22 _ (@Tropic.Lin.radd qq6 qq22 _ _ (@Tropic.spot_intro qq6 qq22 36 _ 43 rfl rfl) qq15 _ (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) _ _
       (@Tropic.spot_intro qq6 qq22 37 _ 43 rfl rfl) (@Tropic.Op.subRow qq6 _ qq15)) _ (@Tropic.Lin.radd qq6 qq22 _ _ qq156 _ _ (@Tropic.spot_intro qq6 qq22 37 _ 43 rfl rfl) _ _ qq112 (@Tropic.Op.subRow qq6 _ _)))
     have qq166 := fun (qq164 : Tropic.Good qq6 false false qq13) => @Iff.mp (0 < qq7) (¬Tropic.Good qq6 true true qq7) (Tropic.Op.ltNot qq6 qq49 qq7) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good qq6 qq7 qq13 rfl true true)
       (@Tropic.Step.of_zero qq6 qq13 _ qq164))
     have qq173 := Tropic.spot_intro qq6 qq22 13 (floorWide z) 43 rfl rfl
     have qq174 := @Iff.mp _ (¬Tropic.Cmp qq6 qq15 (floorWide z) qq10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
     have qq175 := Tropic.spot_intro qq6 qq22 14 (Tropic.Step.cost qq6 (floorWide z)) 43 rfl rfl
     have qq176 := Tropic.Mag.marked _ _ _ _ _ qq175 (@Tropic.Mag.rightMark qq6 qq108 _ _ qq121)
     have qq177 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v qq17.u) (floorWide z) qq10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
     have qq178 := Tropic.Mag.weak _ _ _ qq30 _ _ qq173 _ _ qq175 (Tropic.Step.cost_lb qq6 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ qq177) (Tropic.Mag.twoMark qq6 qq108)
     have qq179 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq108 _ qq148) _ (Tropic.Mag.plus _ _ _ _ qq176 _ qq178)
     have qq180 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) _ _ qq173 qq174 qq120 _ qq179 (@Tropic.checked qq6 qq22 _ 43 rfl rfl)
     have qq181 := Tropic.spot_intro qq6 qq22 15 (Scale.v (d z)) 43 rfl rfl
     have qq182 := @Iff.mp _ (¬Tropic.Cmp qq6 (floorWide z) (Scale.v (d z)) qq10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
     have qq183 := Tropic.spot_intro qq6 qq22 16 (Tropic.Step.cost qq6 (Scale.v (d z))) 43 rfl rfl
     have qq184 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark qq6 qq108 _ qq107 (@Tropic.Mag.leftMark qq6 qq108 _ _ (@Tropic.Mag.rootMark qq6 qq108)))
     have qq185 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v qq17.u) (Scale.v (d z)) qq10) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
     have qq186 := Tropic.Mag.weak _ _ _ qq30 _ _ qq181 _ _ qq183 (Tropic.Step.cost_lb qq6 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ qq185) (Tropic.Mag.twoMark qq6 qq108)
     have qq187 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq183 qq184) _ qq186
     have qq188 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq108 _ qq148) _ qq187
     have qq189 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) _ _ qq181 qq182 qq120 _ qq188 (@Tropic.checked qq6 qq22 _ 43 rfl rfl)
     have qq191 := Tropic.spot_intro qq6 qq22 17 qq17.bar 43 rfl rfl
     have qq192 := Tropic.Mag.weak _ _ _ _ _ _ qq191 _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) (@And.right _ _ (@Settings.on_r qq17)) (Tropic.Step.cmp_z _ _ _ _ qq119) (@Tropic.Mag.rightMark qq6 qq108 _ qq107
       (@Tropic.Mag.leftMark qq6 qq108 _ _ (@Tropic.Mag.rootMark qq6 qq108)))
     have qq193 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) _ _ qq191 qq119 qq120 _ qq192 (@Tropic.checked qq6 qq22 _ 43 rfl rfl)
     have qq194 := Tropic.spot_intro qq6 qq22 18 (Scale.v qq17.h) 43 rfl rfl
     have qq195 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps qq17)))
     have qq196 := @Iff.mp _ (¬Tropic.Cmp qq6 qq107 (Scale.v qq17.h) qq10) (@Iff.refl _) (And.left (And.right qq195))
     have qq197 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq22 19 _ 43 rfl rfl) (@Tropic.Mag.rightMark qq6 qq108 _ _ (@Tropic.Mag.rootMark qq6 qq108))
     have qq198 := Tropic.Mag.plus _ _ _ _ qq197 _ (@Tropic.Mag.weak qq6 qq22 qq108 qq30 _ _ qq194 _ _ (@Tropic.spot_intro qq6 qq22 19 _ 43 rfl rfl) (@Tropic.Step.cost_lb qq6 _) (@Tropic.Step.cmp_z qq6 qq107 _ qq10 qq196)
       (Tropic.Mag.twoMark qq6 qq108))
     have qq199 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq108 _ qq148) _ qq198
     have qq200 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) _ _ qq194 qq196 qq120 _ qq199 (@Tropic.checked qq6 qq22 _ 43 rfl rfl)
     have qq202 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq6 qq22 21 _ 43 rfl rfl) qq122
     have qq203 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v qq17.h) qq18 qq10) (@Iff.refl _) (@And.right _ _ (And.right qq195))
     have qq204 := Tropic.Mag.weak _ _ _ qq30 _ _ (Tropic.spot_intro qq6 qq22 20 qq18 43 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq22 21 _ 43 rfl rfl) (Tropic.Step.cost_lb qq6 qq18) (Tropic.Step.cmp_z _ _ _ _ qq203)
       (Tropic.Mag.twoMark qq6 qq108)
     have qq205 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq108 _ qq148) _ (Tropic.Mag.plus _ _ _ _ qq202 _ qq204)
     have qq206 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 20 qq18 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right qq195))) qq120 _ qq205
       (@Tropic.checked qq6 qq22 _ 43 rfl rfl)
     have qq211 := Tropic.spot_intro qq6 qq22 36 (Tropic.Op.sub qq6 (Slot.t t) qq15) 43 rfl rfl
     have qq212 := @Iff.mp _ (Tropic.Good qq6 true true (Tropic.Op.sub qq6 (Slot.t t) qq15)) (Tropic.Op.leSub qq6 (Slot.t t) qq15) (And.right (@And.right _ _ qqi2))
     have qq213 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ qq211 qq212
     have qq231 := Tropic.checked qq6 qq22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 3)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.Pack.spot (Nat.pow 43 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 28)) (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 30)) (Tropic.Pack.spot
       (Nat.pow 43 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30)))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))) 1))) 43 rfl rfl
     have qq289 := Tropic.spot_intro qq6 qq22 33 (Tropic.Op.sub qq6 qq13 qq15) 43 rfl rfl
     have qq290 := @Iff.mp _ (Tropic.Good qq6 true true (Tropic.Op.sub qq6 qq13 qq15)) (Tropic.Op.leSub qq6 qq13 qq15) (And.left (@And.right _ _ qqi1))
     have qq291 := Tropic.spot_intro qq6 qq22 35 (Tropic.Op.sub qq6 (HB.b (Slot.I s)) (2 * Slot.a s)) 43 rfl rfl
     have qq292 := Tropic.Op.leSub qq6 (HB.b (Slot.I s)) (2 * Slot.a s)
     have qq293 := @Iff.mp _ (Tropic.Good qq6 true true (Tropic.Op.sub qq6 (HB.b (Slot.I s)) (2 * Slot.a s))) qq292 (b_le s)
     have qq294 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33))) (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq289 qq290) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 35)))
       (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq291 qq293)
     have qq298 := fun (qq296 : Tropic.Good qq6 true true qq13) => @Iff.mp (0 < qq7) (¬Tropic.Good qq6 true true qq7) (Tropic.Op.ltNot qq6 qq49 qq7) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good qq6 qq7 qq13 rfl true true) qq296)
     have qq316 := fun (qq305 : ¬Tropic.Cmp qq6 qq30 (Slot.t s) qq15) => have qq308 := (fun (qq307 : Tropic.Promo qq6 true (Slot.t s) qq15) => qq305 (Tropic.Step.promo_cmp _ _ _ _ qq307) :); have qq309 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) qq308 :); have qq310 := (Tropic.Lin.plus _ _ _ _ _ qq158 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) qq309 :); have qq313 := (fun (qq306 : ¬Tropic.Promo qq6 true (Slot.t s)
       (Slot.t s - Slot.t t)) => have qq311 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 36))) qq213 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 38))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq156 qq306) :);
       (Tropic.Lin.finish qq6 qq22 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 43 6)) qq112 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 36)) (Tropic.Pack.spot
       (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 37)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 38)) (Tropic.Pack.spot (Nat.pow 43 37))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 38)))))
       (Tropic.Lin.plus _ _ _ _ _ qq310 _ qq311) 0 (@Tropic.checked qq6 qq22 _ 43 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq6 qq49 (Slot.t s)) (Slot.t_pos s)) :) :); have qq314 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction qq313) :); have qq315 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq156 _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qqi6) (Tropic.Step.cmp_link _ qq30 _ _ qq314 qq116) _
       (@Tropic.Mag.plus qq6 qq22 qq18 _ (@Tropic.Mag.strong qq6 qq22 qq18 _ qq10 _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) qq15 _ (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) qq128 qq120) _ (@Tropic.Mag.plus qq6 qq22 qq18 _
       (@Tropic.Mag.strong qq6 qq22 qq18 qq30 qq15 _ (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) _ _ qq112 qq305 (Tropic.Step.cmp_z _ _ _ _ qq128)) _ (@Tropic.Mag.weak qq6 qq22 qq18 qq30 _ _ qq112 _ _ qq156 qq314 qq116
       (Tropic.Mag.twoMark qq6 qq18)))) (@Tropic.checked qq6 qq22 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ qq315 :)
     have qq317 := Tropic.Mag.weak _ _ _ _ _ _ qq112 _ _ (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) (Classical.byContradiction qq316) qq116 (Tropic.Mag.twoMark qq6 qq108)
     have qq341 := Tropic.Op.ltNot qq6 (HB.a (Slot.I t)) (HB.b (Slot.I t))
     have qq343 := fun (qq340 : ¬Tropic.Good qq6 true false (Tropic.Op.sub qq6 (HB.b (Slot.I t)) (HB.a (Slot.I t)))) => Iff.mp qq341 (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq6 _ _) (@Tropic.Step.sign_cover qq6 _ qq340))
     have qq344 := Tropic.Lin.ofGood _ _ _ qq16 _ _ _ (@Tropic.spot_intro qq6 qq22 39 _ 43 rfl rfl) (Classical.byContradiction qq343)
     have qq345 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 39)) qq344 2
     have qq346 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 35))) (@Tropic.Lin.ofGood qq6 qq22 _ qq16 _ _ _ qq291 qq293) _ qq345
     have qq433 := @Iff.mp _ (¬Tropic.Cmp qq6 qq18 qq10 qq9) (@Iff.refl _) qqi4
     have qq434 := Tropic.checked qq6 qq22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 43 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 43 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))))))) 43 rfl rfl
     have qq439 := fun (qq1 : ¬qq2 < qq3) => have qq40 := (fun (qq38 : ¬Tropic.Op.le qq6 qq3 qq2) => qq1 (@Iff.mpr _ _ (@Tropic.Op.ltNot qq6 qq2 qq3) qq38) :); have qq41 := (@Iff.mp _ (Tropic.Good qq6 true true (Tropic.Op.sub qq6 qq3 qq2))
       (Tropic.Op.leSub qq6 qq3 qq2) (Classical.byContradiction qq40) :); have qq42 := (Tropic.Lin.ofGood _ _ _ qq12 _ _ _ (@Tropic.spot_intro qq6 qq22 28 _ 43 rfl rfl) qq41 :); have qq45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 43 28))) qq42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30))) (Tropic.Lin.ofGood _ _ _ qq12 _ _ _ qq43 qq44) :); have qq284 := (fun (qq132 : Tropic.Cmp qq6 qq30 qq13 qq7) =>
       have qq167 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 5 qq13 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 3 qq7 43 rfl rfl) qq132 qq166 (Tropic.Mag.twoMark qq6 qq108) :); have qq168 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.times _ _ _ _ qq129 2) _ qq167 :); have qq219 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 5 qq13 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 3 qq7 43 rfl rfl) qq132 qq166 (Tropic.Mag.twoMark qq6 qq18) :);
       have qq224 := (fun (qq134 : Tropic.Cmp qq6 qq30 qq12 qq8) => have qq136 := (Tropic.Op.maxComp qq6 qq7 (HB.a (Slot.I t)) (Tropic.Step.cmp_link _ _ _ _ qq134 qq70) :); have qq137 := (Tropic.Lin.ofGood _ _ _ qq8 _ _ _ qq23
       (Tropic.Step.of_zero _ _ true qq136) :); have qq143 := (fun (qq141 : Tropic.Good qq6 true true qq8) => have qq142 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX qq6 qq7 (HB.a (Slot.I t))) qq141 :);
       (Tropic.Step.cmp_link _ _ _ _ qq134 qq70 qq142 :) :); have qq145 := (fun (qq135 : ¬Tropic.Promo qq6 false qq8 qq9) => have qq138 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) qq135 :);
       have qq139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23))) qq137 (Tropic.Pack.spot (Nat.pow 43 0)) qq138 :); have qq140 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true qq8 _ qq28) _ qq139 :); (Tropic.Lin.finish qq6 qq22 true qq8 true (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.spot_intro qq6 qq22 12 qq8 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 24)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.spot (Nat.pow 43 0)))) qq140 0 (@Tropic.checked qq6 qq22 _ 43 rfl rfl) qq143 :) :);
       have qq146 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq145) :); have qq147 := (Tropic.Step.cmp_link _ qq30 _ _ qq146 (Tropic.Step.cmp_link _ _ _ _ qq134 qq70) :); have qq155 := (Tropic.Mag.strong _ _ qq18 _ _ _
       (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qqi4) qq147 :); have qq160 := (Tropic.Mag.strong _ _ qq108 _ _ _
       (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qqi4) qq147 :); have qq161 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.times qq6 qq22 qq108 _ qq123 2) _ qq160 :); have qq162 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq6 qq22 qq108 _ (Tropic.Mag.ofUnit _ _ qq108 _ qq118) 2) _ qq161 :); have qq163 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus qq6 qq22 qq108 _ (@Tropic.Mag.times qq6 qq22 qq108 _ qq109 2) _ (Tropic.Mag.ofUnit _ _ qq108 _ qq110)) _ qq162 :); have qq208 := (fun (qq159 : Tropic.Promo qq6 true (Slot.t s) qq15) =>
       have qq169 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq6 qq22 qq108 _ (@Tropic.Mag.weak qq6 qq22 qq108 qq30 qq12 _ (Tropic.spot_intro qq6 qq22 4 qq12 43 rfl rfl) qq8 _ (Tropic.spot_intro qq6 qq22 12 qq8 43 rfl rfl) qq134 qq70
       (Tropic.Mag.twoMark qq6 qq108)) 2) _ (@Tropic.Mag.times qq6 qq22 qq108 _ (@Tropic.Mag.weak qq6 qq22 qq108 qq30 _ _ qq112 qq15 _ (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) (@Tropic.Step.promo_cmp qq6 _ qq15 _ qq159) qq116
       (Tropic.Mag.twoMark qq6 qq108)) 2) :); have qq170 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq6 qq22 qq108 _ (@Tropic.Mag.weak qq6 qq22 qq108 qq30 qq8 _ (Tropic.spot_intro qq6 qq22 12 qq8 43 rfl rfl) qq9 _
       (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) qq146 (Tropic.Step.cmp_link _ _ _ _ qq134 qq70) (Tropic.Mag.twoMark qq6 qq108)) 2) _ qq169 :); have qq171 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq126 _ qq168) _ qq170 :);
       have qq172 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qqi4) qq147 _ (Tropic.Mag.plus _ _ _ _ qq163 _ qq171)
       (@Tropic.checked qq6 qq22 _ 43 rfl rfl) :); have qq190 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq172 qq180) qq189 :); have qq201 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq190 qq193) qq200 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq201 qq206) :) :); have qq209 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) qq208 :); have qq210 := (Tropic.Lin.plus _ _ _ _ _ qq158
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) qq209 :); have qq216 := (fun (qq157 : ¬Tropic.Promo qq6 true (Slot.t s) (Slot.t s - Slot.t t)) => have qq214 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 36))) qq213 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 38))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq156 qq157) :); (Tropic.Lin.finish qq6 qq22 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 43 6)) qq112
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 36)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 37)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 38)) (Tropic.Pack.spot (Nat.pow 43 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 38))))) (Tropic.Lin.plus _ _ _ _ _ qq210 _ qq214) 0 (@Tropic.checked qq6 qq22 _ 43 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq6 qq49
       (Slot.t s)) (Slot.t_pos s)) :) :); have qq217 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq216) :); have qq218 := (Tropic.Mag.strong _ _ qq18 _ _ _ qq156 _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl)
       (@Iff.mp _ _ (@Iff.refl _) qqi6) (Tropic.Step.cmp_link _ qq30 _ _ qq217 qq116) :); have qq220 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq218 2) _ qq219 :); have qq221 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.times qq6 qq22 qq18 _ (@Tropic.Mag.weak qq6 qq22 qq18 qq30 qq8 _ (Tropic.spot_intro qq6 qq22 12 qq8 43 rfl rfl) qq9 _ (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) qq146 (Tropic.Step.cmp_link _ _ _ _ qq134 qq70)
       (Tropic.Mag.twoMark qq6 qq18)) 2) _ (@Tropic.Mag.plus qq6 qq22 qq18 _ (@Tropic.Mag.times qq6 qq22 qq18 _ (@Tropic.Mag.weak qq6 qq22 qq18 qq30 qq12 _ (Tropic.spot_intro qq6 qq22 4 qq12 43 rfl rfl) qq8 _
       (Tropic.spot_intro qq6 qq22 12 qq8 43 rfl rfl) qq134 qq70 (Tropic.Mag.twoMark qq6 qq18)) 2) _ (@Tropic.Mag.times qq6 qq22 qq18 _ (@Tropic.Mag.weak qq6 qq22 qq18 qq30 _ _ qq112 _ _ qq156 qq217 qq116
       (Tropic.Mag.twoMark qq6 qq18)) 2)) :); have qq222 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq155 _ qq220) _ qq221 :); have qq223 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qqi4) qq147 _ (Tropic.Mag.plus _ _ _ _ qq154 _ qq222) (@Tropic.checked qq6 qq22 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ qq223 :) :);
       have qq225 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq22 12 qq8 43 rfl rfl) qq224 :); have qq228 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq12 _ qq34) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 12))) qq225 :); have qq233 := (fun (qq227 : ¬Tropic.Cmp qq6 qq30 qq12 qq19) => have qq229 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq22 25 qq19 43 rfl rfl) qq227 :);
       have qq230 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) qq229 _ qq45 :); (Tropic.Lin.finish qq6 qq22 true qq12 true (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.spot_intro qq6 qq22 4 qq12 43 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.Pack.spot (Nat.pow 43 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 43 28)) (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 29))
       (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 30)) (Tropic.Pack.spot (Nat.pow 43 29))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 28)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30)))))) (Tropic.Lin.plus _ _ _ _ _ qq228 _ qq230) 0 qq231 qq67 :) :); have qq234 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq233) qq70 :);
       have qq235 := (Tropic.Op.minComp qq6 (HB.b (Slot.I s)) (HB.b (Slot.I t)) qq234 :); have qq236 := (fun (qq226 : Tropic.Cmp qq6 qq30 qq12 qq20) => Tropic.Step.cmp_link _ _ _ _ qq226 qq70 qq235 :);
       have qq237 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq22 31 qq20 43 rfl rfl) qq236 :); have qq238 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) qq225 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 43 31))) qq237 :); have qq244 := (fun (qq133 : ¬Tropic.Promo qq6 true qq12 qq14) => have qq239 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) qq133 :);
       have qq240 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30))) (Tropic.Lin.ofGood _ _ _ qq12 _ _ _ qq43 qq44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))) qq239 :);
       have qq241 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 28))) qq42 _ qq240 :); have qq242 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq95 _ qq238) _ qq241 :);
       (Tropic.Lin.finish qq6 qq22 true qq12 true (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.spot_intro qq6 qq22 4 qq12 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 31)) (Tropic.Pack.spot
       (Nat.pow 43 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 28)) (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 26)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 30)) (Tropic.Pack.spot (Nat.pow 43 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 31))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 28))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))))) qq242 0
       (@Tropic.checked qq6 qq22 _ 43 rfl rfl) qq67 :) :); have qq245 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq244) :); have qq246 := (Tropic.Mag.strong _ _ qq18 _ _ _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qqi5) (Tropic.Step.cmp_link _ qq30 _ _ qq245 qq70) :); have qq249 := (Tropic.Mag.strong _ _ qq108 _ _ _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qqi5) (Tropic.Step.cmp_link _ qq30 _ _ qq245 qq70) :); have qq250 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq6 qq22 qq108 _ qq123 2) _ qq249 :);
       have qq251 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq6 qq22 qq108 _ (Tropic.Mag.ofUnit _ _ qq108 _ qq118) 2) _ qq250 :); have qq252 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq22 qq108 _
       (@Tropic.Mag.times qq6 qq22 qq108 _ qq109 2) _ (Tropic.Mag.ofUnit _ _ qq108 _ qq110)) _ qq251 :); have qq254 := (Tropic.Lin.ofGood _ _ _ qq19 _ _ _ (Tropic.spot_intro qq6 qq22 31 qq20 43 rfl rfl)
       (Tropic.Step.of_zero _ _ true qq235) :); have qq260 := (fun (qq258 : Tropic.Good qq6 true true qq19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq233) qq70 (Tropic.Step.sign_zero _ _ qq71 qq258) :); have qq262 := (fun
       (qq253 : ¬Tropic.Promo qq6 true qq19 qq14) => have qq255 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) qq253 :); have qq256 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 31))) qq254 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))) qq255 :); have qq257 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq19 _ qq73) _ qq256 :); (Tropic.Lin.finish qq6 qq22 true qq19 true
       (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.spot_intro qq6 qq22 25 qq19 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.Pack.spot
       (Nat.pow 43 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 31)) (Tropic.Pack.spot (Nat.pow 43 26))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 43 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27)))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))))) qq257 0 (@Tropic.checked qq6 qq22 _ 43 rfl rfl) qq260 :) :); have qq263 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction qq262) :); have qq264 := (Tropic.Mag.weak _ _ _ qq30 _ _ (Tropic.spot_intro qq6 qq22 25 qq19 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) qq263 qq234 (Tropic.Mag.twoMark qq6 qq108) :);
       have qq272 := (fun (qq248 : Tropic.Promo qq6 true (Slot.t s) qq15) => have qq265 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq6 qq22 qq108 _ (@Tropic.Mag.weak qq6 qq22 qq108 qq30 qq12 _
       (Tropic.spot_intro qq6 qq22 4 qq12 43 rfl rfl) qq19 _ (Tropic.spot_intro qq6 qq22 25 qq19 43 rfl rfl) (Classical.byContradiction qq233) qq70 (Tropic.Mag.twoMark qq6 qq108)) 2) _ (@Tropic.Mag.times qq6 qq22 qq108 _
       (@Tropic.Mag.weak qq6 qq22 qq108 qq30 _ _ qq112 qq15 _ (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) (@Tropic.Step.promo_cmp qq6 _ qq15 _ qq248) qq116 (Tropic.Mag.twoMark qq6 qq108)) 2) :); have qq266 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.times _ _ _ _ qq264 2) _ qq265 :); have qq267 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq126 _ qq168) _ qq266 :); have qq268 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qqi5) (Tropic.Step.cmp_link _ qq30 _ _ qq245 qq70) _ (Tropic.Mag.plus _ _ _ _ qq252 _ qq267)
       (@Tropic.checked qq6 qq22 _ 43 rfl rfl) :); have qq269 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq268 qq180) qq189 :); have qq270 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq269 qq193) qq200 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq270 qq206) :) :); have qq273 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) qq272 :); have qq274 := (Tropic.Lin.plus _ _ _ _ _ qq158
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) qq273 :); have qq277 := (fun (qq247 : ¬Tropic.Promo qq6 true (Slot.t s) (Slot.t s - Slot.t t)) => have qq275 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 36))) qq213 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 38))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq156 qq247) :); (Tropic.Lin.finish qq6 qq22 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 43 6)) qq112
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 36)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 37)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 38)) (Tropic.Pack.spot (Nat.pow 43 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 38))))) (Tropic.Lin.plus _ _ _ _ _ qq274 _ qq275) 0 (@Tropic.checked qq6 qq22 _ 43 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq6 qq49
       (Slot.t s)) (Slot.t_pos s)) :) :); have qq278 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq277) :); have qq279 := (Tropic.Mag.strong _ _ qq18 _ _ _ qq156 _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl)
       (@Iff.mp _ _ (@Iff.refl _) qqi6) (Tropic.Step.cmp_link _ qq30 _ _ qq278 qq116) :); have qq280 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq279 2) _ qq219 :); have qq281 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.times qq6 qq22 qq18 _ (@Tropic.Mag.weak qq6 qq22 qq18 qq30 qq19 _ (Tropic.spot_intro qq6 qq22 25 qq19 43 rfl rfl) qq14 _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) qq263 qq234 (Tropic.Mag.twoMark qq6 qq18)) 2) _
       (@Tropic.Mag.plus qq6 qq22 qq18 _ (@Tropic.Mag.times qq6 qq22 qq18 _ (@Tropic.Mag.weak qq6 qq22 qq18 qq30 qq12 _ (Tropic.spot_intro qq6 qq22 4 qq12 43 rfl rfl) qq19 _ (Tropic.spot_intro qq6 qq22 25 qq19 43 rfl rfl)
       (Classical.byContradiction qq233) qq70 (Tropic.Mag.twoMark qq6 qq18)) 2) _ (@Tropic.Mag.times qq6 qq22 qq18 _ (@Tropic.Mag.weak qq6 qq22 qq18 qq30 _ _ qq112 _ _ qq156 qq278 qq116 (Tropic.Mag.twoMark qq6 qq18)) 2)) :);
       have qq282 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq246 _ qq280) _ qq281 :); have qq283 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qqi5) (Tropic.Step.cmp_link _ qq30 _ _ qq245 qq70) _ (Tropic.Mag.plus _ _ _ _ qq154 _ qq282) (@Tropic.checked qq6 qq22 _ 43 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq283 :) :); have qq285 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq22 3 qq7 43 rfl rfl) qq284 :); have qq286 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 3))) qq285 2 :); have qq287 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq13 _ qq131) _ qq286 :); have qq300 := (fun (qq130 : ¬Tropic.Cmp qq6 qq30 qq13 qq16) =>
       have qq288 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro qq6 qq22 11 qq16 43 rfl rfl) qq130 :); have qq295 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 11)) qq288 _ qq294 :);
       (Tropic.Lin.finish qq6 qq22 true qq13 true (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.spot_intro qq6 qq22 5 qq13 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 33)) (Tropic.Pack.spot
       (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 34)) 1) (Tropic.Pack.swap (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 43 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 35)) (Tropic.Pack.spot (Nat.pow 43 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27)))))) (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 35)))))) (Tropic.Lin.plus _ _ _ _ _ qq287 _ qq295) 0 (@Tropic.checked qq6 qq22 _ 43 rfl rfl) qq298 :) :); have qq301 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 5 qq13 43 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq22 11 qq16 43 rfl rfl) (Classical.byContradiction qq300) qq166 (Tropic.Mag.twoMark qq6 qq108) :); have qq318 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq300) qq166 :); have qq351 := (fun
       (qq348 : Tropic.Good qq6 true false qq16) => have qq349 := (Tropic.Step.sign_zero _ _ qq348 (@Iff.mp _ _ (@Tropic.Op.leSub qq6 _ qq15) (@And.left _ _ qqi1)) :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction qq300) qq166 qq349 :) :); have qq392 := (fun (qq29 : ¬Tropic.Cmp qq6 qq30 qq12 qq8) => have qq35 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq22 12 qq8 43 rfl rfl) qq29 :);
       have qq36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq12 _ qq34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) qq35 :); have qq69 := (fun (qq31 : ¬Tropic.Cmp qq6 qq30 qq12 qq19) =>
       have qq37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq22 25 qq19 43 rfl rfl) qq31 :); have qq46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) qq37 _ qq45 :);
       (Tropic.Lin.finish qq6 qq22 true qq12 true (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.spot_intro qq6 qq22 4 qq12 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.Pack.spot (Nat.pow 43 26)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 28)) (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 30)) (Tropic.Pack.spot (Nat.pow 43 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30))))))
       (Tropic.Lin.plus _ _ _ _ _ qq36 _ qq46) 0 (@Tropic.checked qq6 qq22 _ 43 rfl rfl) qq67 :) :); have qq74 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq69) qq70 :); have qq75 := (Tropic.Op.minComp qq6 (HB.b (Slot.I s))
       (HB.b (Slot.I t)) qq74 :); have qq76 := (Tropic.Lin.ofGood _ _ _ qq19 _ _ _ (Tropic.spot_intro qq6 qq22 31 qq20 43 rfl rfl) (Tropic.Step.of_zero _ _ true qq75) :); have qq97 := (fun (qq96 : Tropic.Cmp qq6 qq30 qq12 qq20) =>
       Tropic.Step.cmp_link _ _ _ _ qq96 qq70 qq75 :); have qq98 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq22 31 qq20 43 rfl rfl) qq97 :); have qq99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 12))) qq35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31))) qq98 :); have qq105 := (fun (qq91 : ¬Tropic.Promo qq6 true qq12 qq14) => have qq100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) qq91 :); have qq101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30))) (Tropic.Lin.ofGood _ _ _ qq12 _ _ _ qq43 qq44) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 8))) qq100 :); have qq102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 28))) qq42 _ qq101 :); have qq103 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq95 _ qq99) _ qq102 :);
       (Tropic.Lin.finish qq6 qq22 true qq12 true (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.spot_intro qq6 qq22 4 qq12 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 31)) (Tropic.Pack.spot
       (Nat.pow 43 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 28)) (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 26)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 30)) (Tropic.Pack.spot (Nat.pow 43 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 31))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 28))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))))) qq103 0
       (@Tropic.checked qq6 qq22 _ 43 rfl rfl) qq67 :) :); have qq106 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq105) :); have qq304 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 4 qq12 43 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq22 25 qq19 43 rfl rfl) (Classical.byContradiction qq69) qq70 (Tropic.Mag.twoMark qq6 qq108) :); have qq335 := (fun (qq333 : ¬Tropic.Good qq6 true false qq14) => Tropic.Step.promo_sign _ _ _ _
       (Classical.byContradiction qq105) (Tropic.Step.sign_cover _ _ qq333) :); have qq337 := (fun (qq332 : Tropic.Promo qq6 false qq16 qq14) => Tropic.Step.promo_sign _ _ _ _ qq332 (Classical.byContradiction qq335) :);
       have qq338 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) qq337 :); have qq339 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 8)) qq338 2 :);
       have qq354 := (Tropic.Mag.strong _ _ qq108 _ _ _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qqi5) (Tropic.Step.cmp_link _ qq30 _ _ qq106 qq70) :);
       have qq355 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq108 _ qq118) _ (Tropic.Mag.plus _ _ _ _ qq123 _ qq354) :); have qq356 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq22 qq108 _ (@Tropic.Mag.ofUnit qq6 qq22 qq108 _
       (Tropic.Mag.negUnit _ _ _ qq148)) _ qq111) _ qq355 :); have qq371 := (Tropic.Lin.ofGood _ _ _ qq16 _ _ _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) (Classical.byContradiction qq335) :); have qq372 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.spot (Nat.pow 43 8)) qq371 2 :); have qq384 := (fun (qq77 : Tropic.Promo qq6 true qq19 qq14) => have qq302 := (Tropic.Mag.weak _ _ _ qq30 _ _ (Tropic.spot_intro qq6 qq22 25 qq19 43 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq77) qq74 (Tropic.Mag.twoMark qq6 qq108) :); have qq303 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq129 2) _
       (Tropic.Mag.plus _ _ _ _ qq301 _ qq302) :); have qq326 := (fun (qq90 : Tropic.Promo qq6 true qq16 qq15) => have qq319 := (Tropic.Mag.weak _ _ _ qq30 _ _ (Tropic.spot_intro qq6 qq22 11 qq16 43 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq90) qq318 (Tropic.Mag.twoMark qq6 qq108) :); have qq320 := (Tropic.Mag.plus _ _ _ _ qq304 _ (Tropic.Mag.plus _ _ _ _ qq317 _ qq319) :);
       have qq321 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq111 _ qq127) _ (Tropic.Mag.plus _ _ _ _ qq303 _ qq320) :); have qq322 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qqi5) (Tropic.Step.cmp_link _ qq30 _ _ qq106 qq70) _ qq321 (@Tropic.checked qq6 qq22 _ 43 rfl rfl) :); have qq323 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ qq322 qq180) qq189 :); have qq324 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq323 qq193) qq200 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq324 qq206) :) :);
       have qq327 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) qq326 :); have qq353 := (fun (qq78 : Tropic.Good qq6 false false qq9) => have qq328 := (Tropic.Lin.ofGood _ _ _ qq16 _ _ _
       (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) (Tropic.Step.of_zero qq6 qq9 true qq78) :); have qq329 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) qq328 2 :); have qq330 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) qq327 _ qq329 :); have qq331 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq16 _ qq89) _ qq330 :); have qq347 := (Tropic.Lin.plus _ _ _ _ _ qq331 _
       (Tropic.Lin.plus _ _ _ _ _ qq339 _ qq346) :); (Tropic.Lin.finish qq6 qq22 true qq16 false (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.spot_intro qq6 qq22 11 qq16 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27)))) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 43 34)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 35)) (Tropic.Pack.spot
       (Nat.pow 43 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 39)) (Tropic.Pack.spot (Nat.pow 43 24)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) 2))) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 8)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 35))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 39)) 2)))) qq347 0
       (@Tropic.checked qq6 qq22 _ 43 rfl rfl) qq351 :) :); have qq365 := (fun (qq358 : Tropic.Cmp qq6 qq30 qq16 qq15) => have qq359 := (Tropic.Mag.plus _ _ _ _ qq303 _ (@Tropic.Mag.plus qq6 qq22 qq108 _ qq304 _
       (@Tropic.Mag.plus qq6 qq22 qq108 _ qq317 _ (@Tropic.Mag.weak qq6 qq22 qq108 qq30 qq16 _ (Tropic.spot_intro qq6 qq22 11 qq16 43 rfl rfl) qq15 _ (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) qq358 qq318
       (Tropic.Mag.twoMark qq6 qq108)))) :); have qq360 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq111 _ qq127) _ qq359 :); have qq361 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qqi5) (Tropic.Step.cmp_link _ qq30 _ _ qq106 qq70) _ qq360 (@Tropic.checked qq6 qq22 _ 43 rfl rfl) :); have qq362 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ qq361 qq180) qq189 :); have qq363 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq362 qq193) qq200 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq363 qq206) :) :);
       have qq366 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) qq365 :); have qq375 := (fun (qq357 : ¬Tropic.Promo qq6 true qq16 qq9) => have qq367 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) qq357 :); have qq368 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) qq367 2 :); have qq369 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 43 10))) qq366 _ qq368 :); have qq370 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq16 _ qq89) _ qq369 :); have qq373 := (Tropic.Lin.plus _ _ _ _ _ qq370 _
       (Tropic.Lin.plus _ _ _ _ _ qq372 _ qq346) :); (Tropic.Lin.finish qq6 qq22 true qq16 false (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.spot_intro qq6 qq22 11 qq16 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27)))) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 43 34)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 35)) (Tropic.Pack.spot
       (Nat.pow 43 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 39)) (Tropic.Pack.spot (Nat.pow 43 24)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) 2))) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 8)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 35))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 39)) 2)))) qq373 0
       (@Tropic.checked qq6 qq22 _ 43 rfl rfl) qq351 :) :); have qq376 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq375) :); have qq377 := (Tropic.Mag.weak _ _ _ qq30 _ _ (Tropic.spot_intro qq6 qq22 11 qq16 43 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) qq376 qq318 (Tropic.Mag.twoMark qq6 qq108) :); have qq378 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq124 qq125) _ (Tropic.Mag.plus _ _ _ _ qq129 _ qq377) :);
       have qq379 := (Tropic.Mag.plus _ _ _ _ qq378 _ (@Tropic.Mag.plus qq6 qq22 qq108 _ (Tropic.Mag.plus _ _ _ _ qq301 _ qq302) _ (@Tropic.Mag.plus qq6 qq22 qq108 _ qq304 _ qq317)) :); have qq380 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qqi4) qq353 _ (Tropic.Mag.plus _ _ _ _ qq356 _ qq379) (@Tropic.checked qq6 qq22 _ 43 rfl rfl) :);
       have qq381 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq380 qq180) qq189 :); have qq382 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq381 qq193) qq200 :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ qq382 qq206) :) :); have qq385 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) qq384 :); have qq386 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 31))) qq76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))) qq385 :); have qq387 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq19 _ qq73) _ qq386 :); have qq389 := (fun
       (qq72 : ¬Tropic.Good qq6 true true qq19) => Tropic.Lin.finish qq6 qq22 true qq19 true (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.spot_intro qq6 qq22 25 qq19 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 25)) (Tropic.Pack.spot (Nat.pow 43 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 43 31)) (Tropic.Pack.spot (Nat.pow 43 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 32)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))))) qq387 0
       (@Tropic.checked qq6 qq22 _ 43 rfl rfl) qq72 :); have qq390 := (Tropic.Step.sign_zero _ _ qq71 (Classical.byContradiction qq389) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq69) qq70 qq390 :) :);
       have qq393 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq392) qq70 :); have qq394 := (Tropic.Op.maxComp qq6 qq7 (HB.a (Slot.I t)) qq393 :); have qq395 := (Tropic.Lin.ofGood _ _ _ qq8 _ _ _ qq23
       (Tropic.Step.of_zero _ _ true qq394) :); have qq402 := (fun (qq399 : Tropic.Good qq6 true true qq8) => have qq400 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX qq6 qq7 (HB.a (Slot.I t))) qq399 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction qq392) qq70 qq400 :) :); have qq404 := (fun (qq4 : ¬Tropic.Promo qq6 false qq8 qq9) => have qq396 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) qq4 :);
       have qq397 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23))) qq395 (Tropic.Pack.spot (Nat.pow 43 0)) qq396 :); have qq398 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true qq8 _ qq28) _ qq397 :); (Tropic.Lin.finish qq6 qq22 true qq8 true (Tropic.Pack.spot (Nat.pow 43 12)) (@Tropic.spot_intro qq6 _ 12 qq8 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 24)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.spot (Nat.pow 43 0)))) qq398 0 (@Tropic.checked qq6 qq22 _ 43 rfl rfl) qq402 :) :);
       have qq405 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq404) :); have qq408 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 4 qq12 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 12 qq8 43 rfl rfl)
       (Classical.byContradiction qq392) qq70 (Tropic.Mag.twoMark qq6 qq108) :); have qq416 := (fun (qq407 : Tropic.Promo qq6 true qq16 qq15) => have qq409 := (Tropic.Mag.plus _ _ _ _ qq408 _ (@Tropic.Mag.plus qq6 qq22 qq108 _ qq317 _
       (@Tropic.Mag.weak qq6 qq22 qq108 qq30 qq16 _ (Tropic.spot_intro qq6 qq22 11 qq16 43 rfl rfl) qq15 _ (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) (@Tropic.Step.promo_cmp qq6 qq16 qq15 _ qq407) qq318
       (Tropic.Mag.twoMark qq6 qq108))) :); have qq410 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq22 qq108 _ (Tropic.Mag.times _ _ _ _ qq129 2) _ (@Tropic.Mag.plus qq6 qq22 qq108 _ qq301 _
       (@Tropic.Mag.weak qq6 qq22 qq108 qq30 qq8 _ (Tropic.spot_intro qq6 qq22 12 qq8 43 rfl rfl) qq9 _ (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) qq405 qq393 (Tropic.Mag.twoMark qq6 qq108)))) _ qq409 :);
       have qq411 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq111 _ qq127) _ qq410 :); have qq412 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) _ _
       (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qqi4) (Tropic.Step.cmp_link _ qq30 _ _ qq405 qq393) _ qq411 (@Tropic.checked qq6 qq22 _ 43 rfl rfl) :); have qq413 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ qq412 qq180) qq189 :); have qq414 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq413 qq193) qq200 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq414 qq206) :) :);
       have qq417 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 10 qq15 43 rfl rfl) qq416 :); have qq418 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq404) :);
       have qq419 := (Tropic.Lin.ofGood _ _ true qq16 true _ _ (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) (Tropic.Step.sign_cover _ _ qq418) :); have qq420 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 0))) qq419 2 :); have qq421 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) qq417 _ qq420 :); have qq422 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq16 _ qq89) _ qq421 :);
       have qq427 := (fun (qq406 : ¬Tropic.Promo qq6 false qq16 qq14) => have qq423 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) qq406 :); have qq424 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 43 8)) qq423 2 :); have qq425 := (Tropic.Lin.plus _ _ _ _ _ qq422 _ (Tropic.Lin.plus _ _ _ _ _ qq424 _ qq346) :); (Tropic.Lin.finish qq6 qq22 true qq16 false (Tropic.Pack.spot (Nat.pow 43 11))
       (Tropic.spot_intro qq6 qq22 11 qq16 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 10)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 3)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))) 2)))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 34)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 35)) (Tropic.Pack.spot (Nat.pow 43 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 43 39)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 8)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 35))) (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 43 39)) 2)))) qq425 0 (@Tropic.checked qq6 qq22 _ 43 rfl rfl) qq351 :) :); have qq428 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq427) :); have qq429 := (Tropic.Mag.strong _ _ qq108 _ _ _
       (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) qqi5) (Tropic.Step.cmp_link _ qq30 _ _ qq428 qq318) :); have qq430 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.ofUnit _ _ qq108 _ qq118) _ (Tropic.Mag.plus _ _ _ _ qq123 _ qq429) :); have qq431 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq22 qq108 _ (@Tropic.Mag.ofUnit qq6 qq22 qq108 _
       (Tropic.Mag.negUnit _ _ _ qq148)) _ qq111) _ qq430 :); have qq432 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq22 qq108 _ (Tropic.Mag.marked _ _ _ _ _ qq124 qq125) _ (@Tropic.Mag.plus qq6 qq22 qq108 _ qq129 _
       (@Tropic.Mag.weak qq6 qq22 qq108 qq30 qq16 _ (Tropic.spot_intro qq6 qq22 11 qq16 43 rfl rfl) qq14 _ (Tropic.spot_intro qq6 qq22 8 qq14 43 rfl rfl) qq428 qq318 (Tropic.Mag.twoMark qq6 qq108)))) _ (@Tropic.Mag.plus qq6 qq22 qq108 _
       (@Tropic.Mag.plus qq6 qq22 qq108 _ qq301 _ (@Tropic.Mag.weak qq6 qq22 qq108 qq30 qq8 _ (Tropic.spot_intro qq6 qq22 12 qq8 43 rfl rfl) qq9 _ (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) qq405 qq393 (Tropic.Mag.twoMark qq6 qq108))) _
       (@Tropic.Mag.plus qq6 qq22 qq108 _ qq408 _ qq317)) :); have qq435 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq22 0 qq9 43 rfl rfl) _ _ (Tropic.spot_intro qq6 qq22 1 qq10 43 rfl rfl) qq433
       (Tropic.Step.cmp_link _ qq30 _ _ qq405 qq393) _ (Tropic.Mag.plus _ _ _ _ qq431 _ qq432) qq434 :); have qq436 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq435 qq180) qq189 :); have qq437 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ qq436 qq193) qq200 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq437 qq206) :)
     exact Classical.byContradiction qq439)
  let I := HB.mk _ _ (by (set_option backward.isDefEq.respectTransparency false in
                          have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let qq3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                          have qq4 := Tropic.Op.subRow qq3 (max (Slot.a s) (Slot.a t)) (HB.a (Slot.I s))
                          have qq5 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 0 (fun h => Tropic.Op.sub qq3 (max (Slot.a s) (Slot.a t)) (HB.a (Slot.I s))) (Tropic.fork qq3 1 (fun h => HB.a (Slot.I s)) fun h => max
                            (Slot.a s) (Slot.a t)) }) 0 (Tropic.Op.sub qq3 (max (Slot.a s) (Slot.a t)) (HB.a (Slot.I s))) 7 rfl rfl
                          have qq6 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 0 (fun h => Tropic.Op.sub qq3 (max (Slot.a s) (Slot.a t)) (HB.a (Slot.I s))) (Tropic.fork qq3 1 (fun h => HB.a (Slot.I s)) fun h => max
                            (Slot.a s) (Slot.a t)) }) 1 (HB.a (Slot.I s)) 7 rfl rfl
                          have qq7 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 0 (fun h => Tropic.Op.sub qq3 (max (Slot.a s) (Slot.a t)) (HB.a (Slot.I s))) (Tropic.fork qq3 1 (fun h => HB.a (Slot.I s)) fun h => max
                            (Slot.a s) (Slot.a t)) }) 2 (max (Slot.a s) (Slot.a t)) 7 rfl rfl
                          have qq8 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ qq5 _ _ qq6 _ _ qq7 qq4)
                          have qq9 := Tropic.Lin.ofZero _ _ true (HB.a (Slot.I s)) _ qq8
                          have qq14 := Tropic.Op.maxX qq3 (HB.a (Slot.I s)) (HB.a (Slot.I t))
                          have qq15 := Tropic.Lin.ofGood _ _ true (HB.a (Slot.I s)) false _ _ qq5 qq14
                          have qq18 := fun (qq1 : ¬0 < max (Slot.a s) (Slot.a t)) => have qq12 := (fun (qq10 : ¬Tropic.Good qq3 true true (max (Slot.a s) (Slot.a t))) => qq1 (@Iff.mpr _ _ (@Tropic.Op.ltNot qq3 _ _) qq10) :);
                            have qq13 := (Tropic.Lin.ofGood _ _ _ (HB.a (Slot.I s)) _ _ _ qq7 (Classical.byContradiction qq12) :); have qq16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) qq13
                            (Tropic.Pack.spot (Nat.pow 7 0)) qq15 :); (Tropic.Lin.finish qq3 ({ base := 7, env := Tropic.fork qq3 0 (fun h => Tropic.Op.sub qq3 (max (Slot.a s) (Slot.a t)) (HB.a (Slot.I s))) (Tropic.fork qq3 1 (fun h => HB.a
                                                                         (Slot.I s)) fun h => max (Slot.a s) (Slot.a t)) }) true (HB.a (Slot.I s)) true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl)
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                         (Tropic.Lin.plus _ _ _ _ _ qq9 _ qq16) 0 (@Tropic.checked qq3 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot qq3 _ _) (@HB.a_pos _)) :)
                          exact Classical.byContradiction qq18)) p
  have a : I.a = max s.a t.a := HB.a_mk ..
  have b : I.b = min s.b t.b := HB.b_mk ..
  let u := Slot.mk I (min s.t t.t) (by (set_option backward.isDefEq.respectTransparency false in
                                        have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                        let qq7 : (Tropic.Basis qq4) := { base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Tropic.Op.sub qq4 (Slot.t t) (min (Slot.t s) (Slot.t t))) fun h => min (Slot.t s) (Slot.t t))
                                                                            (Tropic.fork qq4 2 (fun h => Slot.t t) (Tropic.fork qq4 3 (fun h => Tropic.Op.sub qq4 (Slot.t s) (min (Slot.t s) (Slot.t t))) fun h => Slot.t s)) }
                                        have qq8 := Tropic.spot_intro qq4 qq7 1 (min (Slot.t s) (Slot.t t)) 7 rfl rfl
                                        have qq18 := Tropic.Op.ltNot qq4 (Tropic.Step.zero qq4) (Slot.t s)
                                        have qq20 := fun (qq17 : Tropic.Good qq4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq4 true true (Slot.t s)) qq18 (Slot.t_pos s) (Tropic.Step.of_zero qq4 (Slot.t s) true qq17)
                                        have qq25 := Tropic.Lin.ofZero _ _ true (Slot.t t) _ (@Tropic.Lin.radd qq4 qq7 _ _ (@Tropic.spot_intro qq4 qq7 0 _ 7 rfl rfl) _ _ qq8 _ _ (@Tropic.spot_intro qq4 qq7 2 _ 7 rfl rfl)
                                          (@Tropic.Op.subRow qq4 _ _))
                                        have qq27 := fun (qq1 : ¬0 < min (Slot.t s) (Slot.t t)) => have qq6 := (fun (qq2 : ¬Tropic.Good qq4 true true (min (Slot.t s) (Slot.t t))) => qq1 (@Iff.mpr _ _ (@Tropic.Op.ltNot qq4 _ _) qq2) :);
                                          have qq9 := (Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ qq8 (Classical.byContradiction qq6) :); have qq11 := (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ qq8 (Classical.byContradiction qq6) :);
                                          have qq16 := (fun (qq10 : ¬Tropic.Cmp qq4 (Tropic.Step.two qq4) (Slot.t s) (Tropic.Op.sub qq4 (Slot.t s) (min (Slot.t s) (Slot.t t)))) => have qq12 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                          (@Tropic.spot_intro qq4 qq7 3 _ 7 rfl rfl) qq10 :); have qq13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq11 (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 7 3))) qq12 :); have qq14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq4 qq7 _ _ _ (@Tropic.Lin.radd qq4 qq7 _ _ (@Tropic.spot_intro qq4 qq7 3 _ 7 rfl rfl) _ _ qq8 _ _
                                          (Tropic.spot_intro qq4 qq7 4 (Slot.t s) 7 rfl rfl) (@Tropic.Op.subRow qq4 _ _))) _ qq13 :); (Tropic.Lin.finish qq4 qq7 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 7 4))
                                          (Tropic.spot_intro qq4 qq7 4 (Slot.t s) 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 7 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) qq14 0
                                          (@Tropic.checked qq4 qq7 _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot qq4 _ _) (@Slot.t_pos s)) :) :); have qq21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq16) qq20 :);
                                          have qq22 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp qq4 (Slot.t s) (Slot.t t) qq21) :); have qq23 := (Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _
                                          (@Tropic.spot_intro qq4 qq7 0 _ 7 rfl rfl) qq22 :); have qq24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq9 (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 7 0))) qq23 :); (Tropic.Lin.finish qq4 qq7 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ qq25 _ qq24) 0 (@Tropic.checked qq4 qq7 _ 7 rfl rfl)
                                                                      (@Iff.mp _ _ (@Tropic.Op.ltNot qq4 _ _) (@Slot.t_pos t)) :)
                                        exact Classical.byContradiction qq27)) (by
    rw [a,b]
    exact (min_le_left ..).trans (s.b_le.trans (by gcongr; exact le_max_left ..)))
  have Iu : u.I = I := Slot.I_mk ..
  have tu : u.t = min s.t t.t := Slot.t_mk ..
  have us : u ≤ s := by
    rw [Slot.le_def,HB.subset,Iu,a,b,tu]
    exact ⟨⟨le_max_left ..,min_le_left ..⟩,min_le_left ..⟩
  have ut : u ≤ t := by
    rw [Slot.le_def,HB.subset,Iu,a,b,tu]
    exact ⟨⟨le_max_right ..,min_le_right ..⟩,min_le_right ..⟩
  refine ⟨_,us,ut,h.left,h.left.mono us,h.pos,?_,?_,?_⟩
  · rw [Slot.a,Slot.a,Iu,a]; (set_option backward.isDefEq.respectTransparency false in
                              let qq2 := z.toSettings
                              have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                              let qq6 := Tropic.Op.sub qq5 (max (Slot.a s) (Slot.a t)) (HB.a (Slot.I s))
                              have qq7 := Tropic.Op.subRow qq5 (max (Slot.a s) (Slot.a t)) (HB.a (Slot.I t))
                              let qq8 := Tropic.Step.one qq5
                              let qq9 := HB.a (Slot.I s) - max (Slot.a s) (Slot.a t)
                              let qq10 : (Tropic.Basis qq5) := { base := 13, env := Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => Slot.a s - Slot.a t) fun h => qq8) (Tropic.fork qq5 2 (fun h => qq9) fun h => qq6))
                                                                   (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => HB.a (Slot.I s)) fun h => max (Slot.a s) (Slot.a t)) (Tropic.fork qq5 6 (fun h => Tropic.Op.sub qq5 (max (Slot.a s)
                                (Slot.a t)) (HB.a (Slot.I t))) fun h => HB.a (Slot.I t))) }
                              have qq11 := Tropic.spot_intro qq5 qq10 6 (Tropic.Op.sub qq5 (max (Slot.a s) (Slot.a t)) (HB.a (Slot.I t))) 13 rfl rfl
                              have qq12 := Tropic.spot_intro qq5 qq10 7 (HB.a (Slot.I t)) 13 rfl rfl
                              have qq13 := Tropic.spot_intro qq5 qq10 5 (max (Slot.a s) (Slot.a t)) 13 rfl rfl
                              have qq14 := Tropic.Lin.radd _ _ _ _ qq11 _ _ qq12 _ _ qq13 qq7
                              have qq15 := Tropic.spot_intro qq5 qq10 0 (Slot.a s - Slot.a t) 13 rfl rfl
                              have qq16 := Tropic.spot_intro qq5 qq10 4 (HB.a (Slot.I s)) 13 rfl rfl
                              have qq17 := Tropic.Op.subRow qq5 (HB.a (Slot.I s)) (HB.a (Slot.I t))
                              have qq18 := Tropic.Lin.radd _ _ _ _ qq15 _ _ qq12 _ _ qq16 qq17
                              have qq19 := Tropic.Lin.rzPlus _ _ _ qq14 _ (Tropic.Lin.rzNeg _ _ _ qq18)
                              have qq20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 _ _ (@Tropic.Lin.radd qq5 _ qq6 _ (@Tropic.spot_intro qq5 _ 3 qq6 13 rfl rfl) _ _ (@Tropic.spot_intro qq5 _ 4 _ 13 rfl rfl) _ _
                                (@Tropic.spot_intro qq5 _ 5 _ 13 rfl rfl) (@Tropic.Op.subRow qq5 _ _))) _ qq19
                              let qq22 := Tropic.Step.two qq5
                              have qq23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq10 _ (@Tropic.Lin.radd qq5 qq10 qq6 _ (@Tropic.spot_intro qq5 qq10 3 qq6 13 rfl rfl) _ _ qq16 _ _ qq13 (@Tropic.Op.subRow qq5 _ _))) _
                                (@Tropic.Lin.rzNeg qq5 qq10 _ (@Tropic.Lin.radd qq5 qq10 qq9 _ (Tropic.spot_intro qq5 qq10 2 qq9 13 rfl rfl) _ _ qq13 _ _ qq16 (@Tropic.Op.subRow qq5 _ _)))
                              have qq28 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps qq2)))
                              have qq29 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v qq2.u) qq2.bar qq8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps qq2)))
                              have qq30 := Tropic.Step.cmp_link qq5 (Scale.v qq2.r) qq2.bar qq8 (And.left qq28) (Tropic.Step.cmp_z _ _ _ _ qq29)
                              have qq40 := Tropic.Op.maxX qq5 (HB.a (Slot.I s)) (HB.a (Slot.I t))
                              have qq48 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v qq2.G) qq8 (Slot.a s - Slot.a t)) (@Iff.refl _) (near_a h)
                              have qq49 := Tropic.checked qq5 qq10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
                              have qq51 := fun (qq1 : ¬AlmostEq (Scale.v qq2.G) (HB.a (Slot.I s)) (max (Slot.a s) (Slot.a t))) => have qq27 := (fun (qq26 : ¬Tropic.Cmp qq5 (Scale.v qq2.G) qq8 qq9) => qq1 (@Iff.mpr _ _
                                (@Iff.refl _) qq26) :); have qq31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq27) qq30 :); have qq33 := (fun (qq21 : ¬Tropic.Cmp qq5 qq22 qq9 qq6) =>
                                have qq24 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq10 3 qq6 13 rfl rfl) qq21 :); have qq25 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq9 _ qq23) (Tropic.Pack.spot
                                (Nat.pow 13 3)) qq24 :); (Tropic.Lin.finish qq5 qq10 false qq9 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro qq5 qq10 2 qq9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.spot (Nat.pow 13 3))) qq25 0
                                (@Tropic.checked qq5 qq10 _ 13 rfl rfl) qq31 :) :); have qq34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq33) qq31 :); have qq35 := (Tropic.Op.maxComp qq5 (HB.a (Slot.I s)) (HB.a
                                (Slot.I t)) qq34 :); have qq36 := (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq11 (Tropic.Step.of_zero _ _ true qq35) :); have qq42 := (fun (qq39 : Tropic.Good qq5 true true qq6) => Tropic.Step.cmp_link _ _ _ _
                                (Classical.byContradiction qq33) qq31 (Tropic.Step.sign_zero _ _ qq40 qq39) :); have qq44 := (fun (qq3 : ¬Tropic.Promo qq5 false qq6 (Slot.a s - Slot.a t)) => have qq37 := (Tropic.Lin.plus _ _ _ _
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) qq36 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq15 qq3) :); have qq38 := (Tropic.Lin.plus _ _ _ _ _
                                (Tropic.Lin.ofZero _ _ true qq6 _ qq20) _ qq37 :); (Tropic.Lin.finish qq5 qq10 true qq6 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro qq5 _ 3 qq6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 13 6))) (Tropic.Pack.spot (Nat.pow 13 0)))) qq38 0 (@Tropic.checked qq5 qq10 _ 13 rfl rfl) qq42 :) :); have qq45 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq44) :);
                                have qq46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq10 1 qq8 13 rfl rfl) _ _ (Tropic.spot_intro qq5 qq10 2 qq9 13 rfl rfl) (Classical.byContradiction qq27) qq30 (Tropic.Mag.rootMark qq5
                                (Scale.v qq2.G)) :); have qq47 := (Tropic.Mag.plus _ _ _ _ qq46 _ (@Tropic.Mag.plus qq5 qq10 _ _ (@Tropic.Mag.weak qq5 qq10 _ qq22 qq9 _ (Tropic.spot_intro qq5 qq10 2 qq9 13 rfl rfl) qq6 _
                                (Tropic.spot_intro qq5 qq10 3 qq6 13 rfl rfl) (Classical.byContradiction qq33) qq31 (@Tropic.Mag.twoMark qq5 _)) _ (@Tropic.Mag.weak qq5 qq10 _ qq22 qq6 _
                                (Tropic.spot_intro qq5 qq10 3 qq6 13 rfl rfl) _ _ qq15 qq45 qq34 (@Tropic.Mag.twoMark qq5 _))) :); have qq50 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq15 _ _ (Tropic.spot_intro qq5 qq10 1 qq8 13 rfl rfl) qq48
                                (Tropic.Step.cmp_link _ qq22 _ _ qq45 qq34) _ qq47 qq49 :); (Tropic.Mag.finish _ _ qq50 :)
                              exact Classical.byContradiction qq51)
  · rw [Slot.b,Slot.b,Iu,b]; (set_option backward.isDefEq.respectTransparency false in
                              let qq2 := z.toSettings
                              have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                              let qq6 := Tropic.Op.sub qq5 (HB.b (Slot.I s)) (min (Slot.b s) (Slot.b t))
                              have qq7 := Tropic.Op.subRow qq5 (HB.b (Slot.I s)) (min (Slot.b s) (Slot.b t))
                              let qq8 := Tropic.Step.one qq5
                              have qq9 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Slot.b s - Slot.b t) (Tropic.fork qq5 1 (fun h => qq8) fun h => qq6)) (Tropic.fork qq5 4 (Tropic.fork qq5 3
                                (fun h => min (Slot.b s) (Slot.b t)) fun h => HB.b (Slot.I s)) (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 (HB.b (Slot.I t)) (min (Slot.b s) (Slot.b t))) fun h => HB.b (Slot.I t))) }) 2 qq6 13 rfl rfl
                              have qq10 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Slot.b s - Slot.b t) (Tropic.fork qq5 1 (fun h => qq8) fun h => qq6)) (Tropic.fork qq5 4
                                (Tropic.fork qq5 3 (fun h => min (Slot.b s) (Slot.b t)) fun h => HB.b (Slot.I s)) (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 (HB.b (Slot.I t)) (min (Slot.b s) (Slot.b t))) fun h => HB.b (Slot.I t))) }) 3
                                (min (Slot.b s) (Slot.b t)) 13 rfl rfl
                              have qq11 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Slot.b s - Slot.b t) (Tropic.fork qq5 1 (fun h => qq8) fun h => qq6)) (Tropic.fork qq5 4
                                (Tropic.fork qq5 3 (fun h => min (Slot.b s) (Slot.b t)) fun h => HB.b (Slot.I s)) (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 (HB.b (Slot.I t)) (min (Slot.b s) (Slot.b t))) fun h => HB.b (Slot.I t))) }) 4
                                (HB.b (Slot.I s)) 13 rfl rfl
                              have qq12 := Tropic.Lin.radd _ _ _ _ qq9 _ _ qq10 _ _ qq11 qq7
                              have qq13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq5 _ _ _ (@Tropic.spot_intro qq5 _ 5 _ 13 rfl rfl) _ _ qq10 _ _ (@Tropic.spot_intro qq5 _ 6 _ 13 rfl rfl) (@Tropic.Op.subRow qq5 _ _)) _
                                (@Tropic.Lin.radd qq5 _ _ _ (@Tropic.spot_intro qq5 _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq5 _ 6 _ 13 rfl rfl) _ _ qq11 (@Tropic.Op.subRow qq5 _ _))
                              have qq14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq12) _ qq13
                              have qq17 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps qq2)))
                              have qq18 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v qq2.u) qq2.bar qq8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps qq2)))
                              have qq19 := Tropic.Step.cmp_link qq5 (Scale.v qq2.r) qq2.bar qq8 (And.left qq17) (Tropic.Step.cmp_z _ _ _ _ qq18)
                              have qq22 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Slot.b s - Slot.b t) (Tropic.fork qq5 1 (fun h => qq8) fun h => qq6)) (Tropic.fork qq5 4
                                (Tropic.fork qq5 3 (fun h => min (Slot.b s) (Slot.b t)) fun h => HB.b (Slot.I s)) (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 (HB.b (Slot.I t)) (min (Slot.b s) (Slot.b t))) fun h => HB.b (Slot.I t))) }) 5
                                (Tropic.Op.sub qq5 (HB.b (Slot.I t)) (min (Slot.b s) (Slot.b t))) 13 rfl rfl
                              have qq24 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Slot.b s - Slot.b t) (Tropic.fork qq5 1 (fun h => qq8) fun h => qq6)) (Tropic.fork qq5 4
                                (Tropic.fork qq5 3 (fun h => min (Slot.b s) (Slot.b t)) fun h => HB.b (Slot.I s)) (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 (HB.b (Slot.I t)) (min (Slot.b s) (Slot.b t))) fun h => HB.b (Slot.I t))) }) 0
                                (Slot.b s - Slot.b t) 13 rfl rfl
                              have qq28 := Tropic.Op.minX qq5 (HB.b (Slot.I s)) (HB.b (Slot.I t))
                              have qq35 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Slot.b s - Slot.b t) (Tropic.fork qq5 1 (fun h => qq8) fun h => qq6)) (Tropic.fork qq5 4
                                (Tropic.fork qq5 3 (fun h => min (Slot.b s) (Slot.b t)) fun h => HB.b (Slot.I s)) (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 (HB.b (Slot.I t)) (min (Slot.b s) (Slot.b t))) fun h => HB.b
                                (Slot.I t))) }) 1 qq8 13 rfl rfl
                              have qq36 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v qq2.G) qq8 (Slot.b s - Slot.b t)) (@Iff.refl _) (near_b h)
                              have qq38 := Tropic.checked qq5 ({ base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Slot.b s - Slot.b t) (Tropic.fork qq5 1 (fun h => qq8) fun h => qq6)) (Tropic.fork qq5 4 (Tropic.fork qq5 3
                                (fun h => min (Slot.b s) (Slot.b t)) fun h => HB.b (Slot.I s)) (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 (HB.b (Slot.I t)) (min (Slot.b s) (Slot.b t))) fun h => HB.b (Slot.I t))) }) (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                              have qq40 := fun (qq1 : ¬AlmostEq (Scale.v qq2.G) (HB.b (Slot.I s)) (min (Slot.b s) (Slot.b t))) => have qq16 := (fun (qq15 : ¬Tropic.Cmp qq5 (Scale.v qq2.G) qq8 qq6) => qq1 (@Iff.mpr _ _
                                (@Iff.refl _) qq15) :); have qq20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq16) qq19 :); have qq21 := (Tropic.Op.minComp qq5 (HB.b (Slot.I s)) (HB.b (Slot.I t)) qq20 :);
                                have qq23 := (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq22 (Tropic.Step.of_zero _ _ true qq21) :); have qq30 := (fun (qq27 : Tropic.Good qq5 true true qq6) => Tropic.Step.cmp_link _ _ _ _
                                (Classical.byContradiction qq16) qq19 (Tropic.Step.sign_zero _ _ qq28 qq27) :); have qq32 := (fun (qq3 : ¬Tropic.Promo qq5 true qq6 (Slot.b s - Slot.b t)) => have qq25 := (Tropic.Lin.plus _ _ _ _
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) qq23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq24 qq3) :); have qq26 := (Tropic.Lin.plus _ _ _ _ _
                                (Tropic.Lin.ofZero _ _ true qq6 _ qq14) _ qq25 :); (Tropic.Lin.finish qq5 ({ base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Slot.b s - Slot.b t) (Tropic.fork qq5 1 (fun h => qq8) fun h =>
                                                                                                               qq6)) (Tropic.fork qq5 4 (Tropic.fork qq5 3 (fun h => min (Slot.b s) (Slot.b t)) fun h => HB.b (Slot.I s)) (Tropic.fork qq5 5
                                (fun h => Tropic.Op.sub qq5 (HB.b (Slot.I t)) (min (Slot.b s) (Slot.b t))) fun h => HB.b (Slot.I t))) }) true qq6 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro qq5 _ 2 qq6 13 rfl rfl)
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) qq26 0 (@Tropic.checked qq5 _ _ 13 rfl rfl) qq30 :) :); have qq33 := (Tropic.Step.promo_cmp _ _ _ _
                                (Classical.byContradiction qq32) :); have qq34 := (Tropic.Step.cmp_link _ (Tropic.Step.two qq5) _ _ qq33 qq20 :); have qq37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq5 _ _ _ qq8 _ qq35 qq6 _ qq9
                                (Classical.byContradiction qq16) qq19 (@Tropic.Mag.rootMark qq5 _)) _ (@Tropic.Mag.weak qq5 _ _ _ qq6 _ qq9 _ _ qq24 qq33 qq20 (@Tropic.Mag.twoMark qq5 _)) :);
                                have qq39 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq24 _ _ qq35 qq36 qq34 _ qq37 qq38 :); (Tropic.Mag.finish _ _ qq39 :)
                              exact Classical.byContradiction qq40)
  · rw [tu]; (set_option backward.isDefEq.respectTransparency false in
              let qq2 := z.toSettings
              have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
              let qq6 := Tropic.Op.sub qq5 (Slot.t s) (min (Slot.t s) (Slot.t t))
              have qq7 := Tropic.Op.subRow qq5 (Slot.t s) (min (Slot.t s) (Slot.t t))
              let qq8 := Tropic.Step.one qq5
              have qq9 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Slot.t s - Slot.t t) (Tropic.fork qq5 1 (fun h => qq8) fun h => qq6)) (Tropic.fork qq5 4 (Tropic.fork qq5 3 (fun h => min
                (Slot.t s) (Slot.t t)) fun h => Slot.t s) (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 (Slot.t t) (min (Slot.t s) (Slot.t t))) fun h => Slot.t t)) }) 2 qq6 13 rfl rfl
              have qq10 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Slot.t s - Slot.t t) (Tropic.fork qq5 1 (fun h => qq8) fun h => qq6)) (Tropic.fork qq5 4 (Tropic.fork qq5 3 (fun h => min
                (Slot.t s) (Slot.t t)) fun h => Slot.t s) (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 (Slot.t t) (min (Slot.t s) (Slot.t t))) fun h => Slot.t t)) }) 3 (min (Slot.t s) (Slot.t t)) 13 rfl rfl
              have qq11 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Slot.t s - Slot.t t) (Tropic.fork qq5 1 (fun h => qq8) fun h => qq6)) (Tropic.fork qq5 4 (Tropic.fork qq5 3 (fun h => min
                (Slot.t s) (Slot.t t)) fun h => Slot.t s) (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 (Slot.t t) (min (Slot.t s) (Slot.t t))) fun h => Slot.t t)) }) 4 (Slot.t s) 13 rfl rfl
              have qq12 := Tropic.Lin.radd _ _ _ _ qq9 _ _ qq10 _ _ qq11 qq7
              have qq13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq5 _ _ _ (@Tropic.spot_intro qq5 _ 5 _ 13 rfl rfl) _ _ qq10 _ _ (@Tropic.spot_intro qq5 _ 6 _ 13 rfl rfl) (@Tropic.Op.subRow qq5 _ _)) _ (@Tropic.Lin.radd qq5 _ _ _
                (@Tropic.spot_intro qq5 _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq5 _ 6 _ 13 rfl rfl) _ _ qq11 (@Tropic.Op.subRow qq5 _ _))
              have qq14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq12) _ qq13
              have qq17 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps qq2)))
              have qq18 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v qq2.u) qq2.bar qq8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps qq2)))
              have qq19 := Tropic.Step.cmp_link qq5 (Scale.v qq2.r) qq2.bar qq8 (And.left qq17) (Tropic.Step.cmp_z _ _ _ _ qq18)
              have qq22 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Slot.t s - Slot.t t) (Tropic.fork qq5 1 (fun h => qq8) fun h => qq6)) (Tropic.fork qq5 4 (Tropic.fork qq5 3 (fun h => min
                (Slot.t s) (Slot.t t)) fun h => Slot.t s) (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 (Slot.t t) (min (Slot.t s) (Slot.t t))) fun h => Slot.t t)) }) 5 (Tropic.Op.sub qq5 (Slot.t t) (min (Slot.t s) (Slot.t t))) 13 rfl rfl
              have qq23 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Slot.t s - Slot.t t) (Tropic.fork qq5 1 (fun h => qq8) fun h => qq6)) (Tropic.fork qq5 4 (Tropic.fork qq5 3 (fun h => min
                (Slot.t s) (Slot.t t)) fun h => Slot.t s) (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 (Slot.t t) (min (Slot.t s) (Slot.t t))) fun h => Slot.t t)) }) 0 (Slot.t s - Slot.t t) 13 rfl rfl
              have qq34 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Slot.t s - Slot.t t) (Tropic.fork qq5 1 (fun h => qq8) fun h => qq6)) (Tropic.fork qq5 4 (Tropic.fork qq5 3 (fun h => min
                (Slot.t s) (Slot.t t)) fun h => Slot.t s) (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 (Slot.t t) (min (Slot.t s) (Slot.t t))) fun h => Slot.t t)) }) 1 qq8 13 rfl rfl
              have qq35 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v qq2.G) qq8 (Slot.t s - Slot.t t)) (@Iff.refl _) (near_t h)
              have qq37 := Tropic.checked qq5 ({ base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Slot.t s - Slot.t t) (Tropic.fork qq5 1 (fun h => qq8) fun h => qq6)) (Tropic.fork qq5 4 (Tropic.fork qq5 3 (fun h => min
                (Slot.t s) (Slot.t t)) fun h => Slot.t s) (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 (Slot.t t) (min (Slot.t s) (Slot.t t))) fun h => Slot.t t)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
              have qq39 := fun (qq1 : ¬AlmostEq (Scale.v qq2.G) (Slot.t s) (min (Slot.t s) (Slot.t t))) => have qq16 := (fun (qq15 : ¬Tropic.Cmp qq5 (Scale.v qq2.G) qq8 qq6) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq15) :);
                have qq20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq16) qq19 :); have qq21 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp qq5 (Slot.t s) (Slot.t t) qq20) :); have qq29 := (fun
                (qq26 : Tropic.Good qq5 true true qq6) => have qq27 := (Tropic.Step.sign_zero _ _ (Tropic.Op.minX qq5 (Slot.t s) (Slot.t t)) qq26 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq16) qq19 qq27 :) :);
                have qq31 := (fun (qq3 : ¬Tropic.Promo qq5 true qq6 (Slot.t s - Slot.t t)) => have qq24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ qq6 _ _ _ qq22 qq21)
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq23 qq3) :); have qq25 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq6 _ qq14) _ qq24 :); (Tropic.Lin.finish qq5
                ({ base := 13, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => Slot.t s - Slot.t t) (Tropic.fork qq5 1 (fun h => qq8) fun h => qq6)) (Tropic.fork qq5 4 (Tropic.fork qq5 3 (fun h => min (Slot.t s) (Slot.t t)) fun h =>
                Slot.t s) (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 (Slot.t t) (min (Slot.t s) (Slot.t t))) fun h => Slot.t t)) }) true qq6 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro qq5 _ 2 qq6 13 rfl rfl)
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 13 0))))) qq25 0 (@Tropic.checked qq5 _ _ 13 rfl rfl) qq29 :) :); have qq32 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq31) :); have qq33 := (Tropic.Step.cmp_link _
                (Tropic.Step.two qq5) _ _ qq32 qq20 :); have qq36 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq5 _ _ _ qq8 _ qq34 qq6 _ qq9 (Classical.byContradiction qq16) qq19 (@Tropic.Mag.rootMark qq5 _)) _
                (@Tropic.Mag.weak qq5 _ _ _ qq6 _ qq9 _ _ qq23 qq32 qq20 (@Tropic.Mag.twoMark qq5 _)) :); have qq38 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq23 _ _ qq34 qq35 qq33 _ qq36 qq37 :); (Tropic.Mag.finish _ _ qq38 :)
              exact Classical.byContradiction qq39)

end Peer
end Params

theorem Plates.MM_peer {plain} (z : Plates plain) [Pages z] {s t x y A}
    (p : z.Peer s t) (hx : z.Width x) (hy : z.Width y) (c : z.CheapB A) :
    z.MM s x y A = z.MM t x y A := by
  obtain ⟨u,i,j,q⟩ := p.meet
  rw [z.MM_slot p.left i hx hy q.mu c,
      z.MM_slot p.right j hx hy (by (set_option backward.isDefEq.respectTransparency false in
                                     let qq2 := z.toSettings
                                     let qq3 := Scale.v qq2.G
                                     have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let qq6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                     let qq7 := Tropic.Step.two qq6
                                     let qq8 := Slot.mu t - Slot.mu u
                                     have qq9 := Tropic.Op.subRow qq6 (Slot.t s * Slot.ell s) (Slot.t u * Slot.ell u)
                                     let qq10 := Tropic.Step.one qq6
                                     have qq11 := Tropic.spot_intro qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => Slot.mu s - Slot.mu t) (Tropic.fork qq6 1 (fun h => qq10) fun h => qq8)) (Tropic.fork qq6 4
                                       (Tropic.fork qq6 3 (fun h => Slot.t u * Slot.ell u) fun h => Slot.t t * Slot.ell t) (Tropic.fork qq6 5 (fun h => Slot.mu s - Slot.mu u) fun h => Slot.t s * Slot.ell s)) }) 5
                                       (Slot.mu s - Slot.mu u) 13 rfl rfl
                                     have qq12 := Tropic.spot_intro qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => Slot.mu s - Slot.mu t) (Tropic.fork qq6 1 (fun h => qq10) fun h => qq8)) (Tropic.fork qq6 4
                                       (Tropic.fork qq6 3 (fun h => Slot.t u * Slot.ell u) fun h => Slot.t t * Slot.ell t) (Tropic.fork qq6 5 (fun h => Slot.mu s - Slot.mu u) fun h => Slot.t s * Slot.ell s)) }) 3
                                       (Slot.t u * Slot.ell u) 13 rfl rfl
                                     have qq13 := Tropic.spot_intro qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => Slot.mu s - Slot.mu t) (Tropic.fork qq6 1 (fun h => qq10) fun h => qq8)) (Tropic.fork qq6 4
                                       (Tropic.fork qq6 3 (fun h => Slot.t u * Slot.ell u) fun h => Slot.t t * Slot.ell t) (Tropic.fork qq6 5 (fun h => Slot.mu s - Slot.mu u) fun h => Slot.t s * Slot.ell s)) }) 6
                                       (Slot.t s * Slot.ell s) 13 rfl rfl
                                     have qq14 := Tropic.Lin.radd _ _ _ _ qq11 _ _ qq12 _ _ qq13 qq9
                                     have qq15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq6 _ _ _ (@Tropic.spot_intro qq6 _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq6 _ 4 _ 13 rfl rfl) _ _ qq13 (@Tropic.Op.subRow qq6 _ _))
                                     have qq16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 _ _ (@Tropic.Lin.radd qq6 _ qq8 _ (@Tropic.spot_intro qq6 _ 2 qq8 13 rfl rfl) _ _ (@Tropic.spot_intro qq6 _ 3 _ 13 rfl rfl) _ _
                                       (@Tropic.spot_intro qq6 _ 4 _ 13 rfl rfl) (@Tropic.Op.subRow qq6 _ _))) _ (Tropic.Lin.rzPlus _ _ _ qq14 _ qq15)
                                     let qq20 := qq2.bar
                                     have qq21 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v qq2.u) qq20 qq10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps qq2)))
                                     have qq22 := Tropic.Step.cmp_link qq6 (Scale.v qq2.r) qq20 qq10 (@And.right _ _ (@Settings.on_r qq2)) (Tropic.Step.cmp_z _ _ _ _ qq21)
                                     have qq27 := Tropic.spot_intro qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => Slot.mu s - Slot.mu t) (Tropic.fork qq6 1 (fun h => qq10) fun h => qq8)) (Tropic.fork qq6 4
                                       (Tropic.fork qq6 3 (fun h => Slot.t u * Slot.ell u) fun h => Slot.t t * Slot.ell t) (Tropic.fork qq6 5 (fun h => Slot.mu s - Slot.mu u) fun h => Slot.t s * Slot.ell s)) }) 0
                                       (Slot.mu s - Slot.mu t) 13 rfl rfl
                                     have qq34 := Tropic.spot_intro qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => Slot.mu s - Slot.mu t) (Tropic.fork qq6 1 (fun h => qq10) fun h => qq8)) (Tropic.fork qq6 4
                                       (Tropic.fork qq6 3 (fun h => Slot.t u * Slot.ell u) fun h => Slot.t t * Slot.ell t) (Tropic.fork qq6 5 (fun h => Slot.mu s - Slot.mu u) fun h => Slot.t s * Slot.ell s)) }) 1 qq10 13 rfl rfl
                                     have qq35 := @Iff.mp _ (¬Tropic.Cmp qq6 qq3 qq10 (Slot.mu s - Slot.mu t)) (@Iff.refl _) (Params.Peer.mu p)
                                     have qq37 := Tropic.checked qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => Slot.mu s - Slot.mu t) (Tropic.fork qq6 1 (fun h => qq10) fun h => qq8)) (Tropic.fork qq6 4
                                       (Tropic.fork qq6 3 (fun h => Slot.t u * Slot.ell u) fun h => Slot.t t * Slot.ell t) (Tropic.fork qq6 5 (fun h => Slot.mu s - Slot.mu u) fun h => Slot.t s * Slot.ell s)) }) (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                                     have qq39 := fun (qq1 : ¬AlmostEq qq3 (Slot.mu t) (Slot.mu u)) => have qq19 := (fun (qq18 : ¬Tropic.Cmp qq6 qq3 qq10 qq8) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq18) :);
                                       have qq23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq19) qq22 :); have qq25 := (fun (qq17 : Tropic.Cmp qq6 qq7 qq8 (Slot.mu s - Slot.mu u)) =>
                                       have qq24 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq11 _ _ (@Tropic.spot_intro qq6 _ 1 qq10 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Params.Peer.mu _ s u q)) (Tropic.Step.cmp_link _ _ _ _ qq17 qq23) _
                                       (@Tropic.Mag.plus qq6 _ qq3 _ (@Tropic.Mag.weak qq6 _ qq3 qq3 qq10 _ (@Tropic.spot_intro qq6 _ 1 qq10 13 rfl rfl) qq8 _ (@Tropic.spot_intro qq6 _ 2 qq8 13 rfl rfl) (Classical.byContradiction qq19) qq22
                                       (@Tropic.Mag.rootMark qq6 qq3)) _ (@Tropic.Mag.weak qq6 _ qq3 qq7 qq8 _ (@Tropic.spot_intro qq6 _ 2 qq8 13 rfl rfl) _ _ qq11 qq17 qq23 (@Tropic.Mag.twoMark qq6 qq3)))
                                       (@Tropic.checked qq6 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq24 :) :); have qq26 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq11 qq25 :); have qq32 := (fun (qq4 : ¬Tropic.Cmp qq6 qq7 qq8
                                       (Slot.mu s - Slot.mu t)) => have qq28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq27 qq4 :); have qq29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) qq26
                                       (Tropic.Pack.spot (Nat.pow 13 0)) qq28 :); have qq30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq8 _ qq16) _ qq29 :); (Tropic.Lin.finish qq6
                                       ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => Slot.mu s - Slot.mu t) (Tropic.fork qq6 1 (fun h => qq10) fun h => qq8)) (Tropic.fork qq6 4 (Tropic.fork qq6 3 (fun h =>
                                       Slot.t u * Slot.ell u) fun h => Slot.t t * Slot.ell t) (Tropic.fork qq6 5 (fun h => Slot.mu s - Slot.mu u) fun h => Slot.t s * Slot.ell s)) }) false qq8 true (Tropic.Pack.spot (Nat.pow 13 2))
                                       (@Tropic.spot_intro qq6 _ 2 qq8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
                                       (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) qq30 0 (@Tropic.checked qq6 _ _ 13 rfl rfl) qq23 :) :);
                                       have qq33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq32) qq23 :); have qq36 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq6 _ qq3 qq3 qq10 _ qq34 qq8 _
                                       (@Tropic.spot_intro qq6 _ 2 qq8 13 rfl rfl) (Classical.byContradiction qq19) qq22 (@Tropic.Mag.rootMark qq6 qq3)) _ (@Tropic.Mag.weak qq6 _ qq3 qq7 qq8 _
                                       (@Tropic.spot_intro qq6 _ 2 qq8 13 rfl rfl) _ _ qq27 (Classical.byContradiction qq32) qq23 (@Tropic.Mag.twoMark qq6 qq3)) :);
                                       have qq38 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq27 _ _ qq34 qq35 qq33 _ qq36 qq37 :); (Tropic.Mag.finish _ _ qq38 :)
                                     exact Classical.byContradiction qq39)) c]

end OAI.NumberTheory.RankCircuits.Square
