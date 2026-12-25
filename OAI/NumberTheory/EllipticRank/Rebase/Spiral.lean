-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.Contract
public import OAI.NumberTheory.EllipticRank.Rebase.Budget
public import OAI.NumberTheory.RankCircuits.VF.ArcSlot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open VF

theorem spiral_res {G : Scale} {p : HPrime} (num : G.Mod p.num)
    {f : ℝˢ → ℝˢ → G.R} (lf : Legal f) {slope : G.R}
    (subadd : ∀ a b c, SliceOK p a c → a ≤ b → b ≤ c → f a c ≤ f a b + f b c)
    (short : ∀ a b, SliceOK p a b → b ≤ 2*a →
      f a b ≤ slope * G.res (share p a b))
    {a b : ℝˢ} (r : SliceOK p a b) :
    f a b ≤ slope * G.res (share p a b) := by
  have e {x y} (s : SliceOK p x y) :
      (f x y).val ≤ₐ[G.v] slope.val * share p x y ↔ f x y ≤ slope * G.res (share p x y) := by
    rw [← Scale.res_le_iff (f x y).mod (slope.mod.mul (s.share_mod G)),
      Scale.res_mul slope.mod (s.share_mod G),Scale.res_val,Scale.res_val]
  exact (e r).mp (spiral num le_rfl lf slope.mod subadd
    (fun x y s h => (e s).mpr (short x y s h)) r)

namespace Params

/-- Width to cover rebased trial, still leaving room above in raw trial. -/
def Slim (z : Params) (x : ℝˢ) := 0 ≤ x ∧ x ≤ z.ledge
end Params

namespace Plates
variable (z : Plates true) [Rooted z]

theorem loft_mod : z.d.Mod z.loft := by
  have d : z.d.v = z.bigger.v := by
    unfold Params.d
    rw [Rooted.roomy (z := z)]
    rfl
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := Params.loft q2
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.v (Params.bigger q2)
   let q7 := Tropic.Step.one q5
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q3 q6 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.loft_gaps q2)))
   let q9 := Tropic.Step.two q5
   let q10 := q2.toSettings
   have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Scale.v q10.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
   have q12 := Tropic.Step.cmp_link q5 (Scale.v q10.sharp) (Scale.v q10.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
   have q13 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2)))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
     Scale.v (Params.d q2)) fun h => q3) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q3) fun h => Tropic.Op.sub q5 (Scale.v (Params.d q2)) q6)) }) 0 q7 9 rfl rfl
   have q14 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 q3 (Scale.v (Params.d q2))) _ (Tropic.Mag.ofOne _ _ _ q13)
   have q15 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2)))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
     Scale.v (Params.d q2)) fun h => q3) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q3) fun h => Tropic.Op.sub q5 (Scale.v (Params.d q2)) q6)) }) 2 (Tropic.Step.cost q5 (Scale.v (Params.d q2))) 9 rfl rfl
   have q16 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q3 (Scale.v (Params.d q2)))
   have q17 := Tropic.Mag.marked _ _ _ _ _ q15 (Tropic.Mag.rightMark _ _ _ _ q16)
   have q18 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q10.u) (Scale.v (Params.d q2)) q7) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
   have q19 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2)))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
     Scale.v (Params.d q2)) fun h => q3) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q3) fun h => Tropic.Op.sub q5 (Scale.v (Params.d q2)) q6)) }) 3 (Scale.v (Params.d q2)) 9 rfl rfl
   have q20 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q3 (Scale.v (Params.d q2)))
   have q21 := Tropic.Mag.weak _ _ _ q9 _ _ q19 _ _ q15 (Tropic.Step.cost_lb q5 (Scale.v (Params.d q2))) (Tropic.Step.cmp_z _ _ _ _ q18) q20
   have q23 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 1 q6 9 rfl rfl) _ _ q19 (@Tropic.Op.subRow q5 _ q6)))
   have q24 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2)))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
     Scale.v (Params.d q2)) fun h => q3) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q3) fun h => Tropic.Op.sub q5 (Scale.v (Params.d q2)) q6)) }) 6 (Tropic.Op.sub q5 (Scale.v (Params.d q2)) q6) 9 rfl rfl
   have q25 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Scale.v (Params.d q2)) q6)) (@Tropic.Op.eqSub q5 _ q6) d
   have q27 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Params.basic q2)) q6 q7) (@Iff.refl _) (@And.left _ _ (@Params.gaps_bigger q2))
   have q29 := fun (q22 : ¬Tropic.Cmp q5 q9 q6 (Scale.v (Params.d q2))) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q19 q22) (Tropic.Pack.spot
     (Nat.pow 9 6)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q24 q25) :); (Tropic.Lin.finish q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Step.cost q5 (Scale.v
                                                                                              (Params.d q2)))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Scale.v (Params.d q2)) fun h => q3) (Tropic.fork q5 5 (fun h =>
                                                                      Tropic.Step.cost q5 q3) fun h => Tropic.Op.sub q5 (Scale.v (Params.d q2)) q6)) }) false q6 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q6 9 rfl rfl)
                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.spot (Nat.pow 9 6))))
                                                                      (Tropic.Lin.plus _ _ _ _ _ q23 _ q26) 0 (@Tropic.checked q5 _ _ 9 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q27) :)
   have q30 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 9 rfl rfl) _ _ q19 (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q27) q20
   have q31 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q14 _ q17) _ (Tropic.Mag.plus _ _ _ _ q21 _ q30)
   have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) q8 q12 _ q31 (@Tropic.checked q5 _ _ 9 rfl rfl)
   have q33 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Params.basic q2)) q3 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.loft_gaps q2)))
   have q34 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2)))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
     Scale.v (Params.d q2)) fun h => q3) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q3) fun h => Tropic.Op.sub q5 (Scale.v (Params.d q2)) q6)) }) 4 q3 9 rfl rfl
   have q35 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2)))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
     Scale.v (Params.d q2)) fun h => q3) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q3) fun h => Tropic.Op.sub q5 (Scale.v (Params.d q2)) q6)) }) 5 (Tropic.Step.cost q5 q3) 9 rfl rfl
   have q36 := Tropic.Mag.weak _ _ _ q9 _ _ q34 _ _ q35 (Tropic.Step.cost_lb q5 q3) (Tropic.Step.cmp_z _ _ _ _ q33) q20
   have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q3 _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ q3 _ q16)) _ q36
   have q40 := fun (q1 : ¬Scale.Mod (Params.d q2) q3) => have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q5 _ 4 q3 9 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q14 _ q37) (@Tropic.checked q5 _ _ 9 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q38) :)
   exact Classical.byContradiction q40)

theorem slim_width {x} (hx : z.Slim x) : z.Width x := by (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1
                                                          let q2 := z.toParams
                                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                          let q6 := Tropic.Step.one q5
                                                          let q8 := Tropic.Step.two q5
                                                          let q9 := q2.toSettings
                                                          have q10 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Scale.v q9.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                          have q11 := Tropic.Step.cmp_link q5 (Scale.v q9.sharp) (Scale.v q9.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                          let q12 := Params.ledge q2
                                                          have q13 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Step.cost q5 q12))
                                                                                                (Tropic.fork q5 3 (fun h => q12) (Tropic.fork q5 4 (fun h => Params.loft q2) fun h => Tropic.Op.sub q5 x q12)) }) 0 q6 9 rfl rfl
                                                          have q14 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v (Params.d q2)) q12) _ (Tropic.Mag.ofOne _ _ _ q13)
                                                          have q15 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Step.cost q5 q12))
                                                                                                (Tropic.fork q5 3 (fun h => q12) (Tropic.fork q5 4 (fun h => Params.loft q2) fun h => Tropic.Op.sub q5 x q12)) }) 2
                                                            (Tropic.Step.cost q5 q12) 9 rfl rfl
                                                          have q16 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v (Params.d q2)) q12)
                                                          have q17 := Tropic.Mag.marked _ _ _ _ _ q15 (Tropic.Mag.rightMark _ _ _ _ q16)
                                                          have q18 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                                          have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Params.basic q2)) q12 q6) (@Iff.refl _) q18
                                                          have q20 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Step.cost q5 q12))
                                                                                                (Tropic.fork q5 3 (fun h => q12) (Tropic.fork q5 4 (fun h => Params.loft q2) fun h => Tropic.Op.sub q5 x q12)) }) 3 q12 9 rfl rfl
                                                          have q21 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v (Params.d q2)) q12)
                                                          have q22 := Tropic.Mag.weak _ _ _ q8 _ _ q20 _ _ q15 (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_z _ _ _ _ q19) q21
                                                          have q24 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Step.cost q5 q12))
                                                                                                (Tropic.fork q5 3 (fun h => q12) (Tropic.fork q5 4 (fun h => Params.loft q2) fun h => Tropic.Op.sub q5 x q12)) }) 5
                                                            (Tropic.Op.sub q5 x q12) 9 rfl rfl
                                                          have q25 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 x q12)) (Tropic.Op.leSub q5 x q12) (@And.right _ _ hx)
                                                          have q37 := And.right (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
                                                          have q38 := @Iff.mp _ (¬Tropic.Cmp q5 q12 (Params.loft q2) q6) (@Iff.refl _) q37
                                                          have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q38 q11 _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q6 _ q13
                                                            (@loft_mod z qi1) (@Tropic.Step.cmp_z q5 q12 _ q6 q38) (@Tropic.Mag.leftMark q5 _ _ q12 q16)) (@Tropic.checked q5 _ _ 9 rfl rfl)
                                                          have q41 := fun (q1 : ¬Params.Width q2 x) => have q7 := (fun (q3 : Tropic.Cmp q5 (Scale.v (Params.d q2)) x q6) => q1 (@And.intro _ _ (@And.left _ _ hx) q3) :); have q30 := (fun
                                                            (q28 : Tropic.Good q5 true true x) => have q29 := (Tropic.Step.sign_zero q5 x (@And.left _ _ hx) q28 :); (Tropic.Step.cmp_z _ _ _ _ q7 q29 :) :); have q32 := (fun
                                                            (q23 : ¬Tropic.Promo q5 true x q12) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q23)
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ _ x _ _ _ q24 q25) :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ x _
                                                            (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) q12 _ q20 x _ (@Tropic.spot_intro q5 _ 1 x 9 rfl rfl) (@Tropic.Op.subRow q5 x q12))) _ q26 :);
                                                            (Tropic.Lin.finish q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => Tropic.Step.cost q5 q12)) (Tropic.fork q5 3
                                                            (fun h => q12) (Tropic.fork q5 4 (fun h => Params.loft q2) fun h => Tropic.Op.sub q5 x q12)) }) true x true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 x 9 rfl rfl)
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) q27 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q30 :) :);
                                                            have q33 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32) :); have q34 := (Tropic.Mag.weak _ _ _ q8 _ _ (@Tropic.spot_intro q5 _ 1 x 9 rfl rfl) _ _ q20 q33
                                                            (@Tropic.Step.cmp_z q5 _ x q6 q7) q21 :); have q35 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q14 _ q17) _ (Tropic.Mag.plus _ _ _ _ q22 _ q34) :);
                                                            have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 x 9 rfl rfl) q7 q11 _ q35 (@Tropic.checked q5 _ _ 9 rfl rfl) :);
                                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q39) :)
                                                          exact Classical.byContradiction q41)

theorem small_num {p} (hp : z.Has p) : z.G.Mod p.num := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := z.toSettings
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.u) q2.bar q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q7 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v q2.u) (Scale.v q2.r)) (Scale.v q2.h)) (Scale.v q2.G))
   have q8 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q7)
   have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4
     (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => HPrime.num p)) }) 1 q2.bar 7 rfl rfl
   have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4
     (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => HPrime.num p)) }) 0 q5 7 rfl rfl
   have q11 := Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q10 (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.rightMark _ _ _ _ q8)
   have q12 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q6 (@Tropic.Step.cmp_link q4 _ _ q5 (@And.right _ _ (@Settings.on_r q2))
     (@Tropic.Step.cmp_z q4 _ _ q5 q6)) _ q11 (@Tropic.checked q4 _ _ 7 rfl rfl)
   have q13 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.r) (Scale.v q2.h) q5) (@Iff.refl _) (And.left (And.right q13))
   have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q10)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _
     (Tropic.Mag.leftMark _ _ _ _ q7))) _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) (@Tropic.Step.cost_lb q4 _) (@Tropic.Step.cmp_z q4 _ _ q5 q14)
     (@Tropic.Mag.twoMark q4 _)))
   have q16 := Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q14 (@Tropic.Step.cmp_link q4 _ _ q5 (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6)) _ q15 (@Tropic.checked q4 _ _ 7 rfl rfl)
   have q17 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4
     (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => HPrime.num p)) }) 4 (Scale.v q2.G) 7 rfl rfl
   have q18 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4
     (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => HPrime.num p)) }) 5 (Tropic.Step.cost q4 (Scale.v q2.G)) 7 rfl rfl
   have q19 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.h) (Scale.v q2.G) q5) (@Iff.refl _) (@And.right _ _ (And.right q13))
   have q20 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v q2.u) (Scale.v q2.r)) (Scale.v q2.h)) (Scale.v q2.G))
   have q21 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q17 _ _ q18 (Tropic.Step.cost_lb q4 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q19) q20
   have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q7)) _ q21
   have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q10)) _ q22
   have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q13))) (@Tropic.Step.cmp_link q4 _ _ q5 (And.right (Settings.on_r q2))
     (Tropic.Step.cmp_z _ _ _ _ q6)) _ q23 (@Tropic.checked q4 _ _ 7 rfl rfl)
   have q25 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q12 q16) q24
   have q27 := fun (q1 : ¬Scale.Mod q2.G (HPrime.num p)) => have q26 := (Tropic.Mag.joinOut _ _ _ _ q25 (@Tropic.Mag.forceOut q4 _ _ _ q5 _ q10 _ _ (@Tropic.spot_intro q4 _ 6 _ 7 rfl rfl) q1 (@Tropic.Step.cmp_link q4 _ _ q5 (And.right
     (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6)) _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 6 _ 7 rfl rfl) q5 _ q10 (@Rooted.prime_small z qi1 p hp) (@Tropic.Step.cmp_z q4 _ _ q5 q1)
     (@Tropic.Mag.leftMark q4 _ _ _ q8)) (@Tropic.checked q4 _ _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q26 :)
   exact Classical.byContradiction q27)

theorem recenter {p} (hp : z.Has p) {a b} (r : SliceOK p a b)
    (ab : a < b) (short : b ≤ 2*a) {w : ℝˢ} (hw : 0 < w) (w₂ : w ≤ z.ledge^2) :
    ∃ (k : ℤˢ) (s : Slot),
      s.a = a*p.num^k ∧ s.b = b*p.num^k ∧ s.b ≤ (2*z.bar)⁻¹ ∧
      z.Extra s ∧ w = s.t * p.log ∧ s.mu = w * share p a b := by
  obtain ⟨k,pos,lo,hi⟩ := slide p r.pos (show 0 < (2*z.bar)⁻¹ by (set_option backward.isDefEq.respectTransparency false in
                                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                  let q3 := z.bar
                                                                  let q4 := (2 * q3)⁻¹
                                                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                  have q7 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => 2 * q3) fun h => q3 }) 0 (2 * q3) 7 rfl rfl
                                                                  have q8 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => 2 * q3) fun h => q3 }) 1 q3 7 rfl rfl
                                                                  have q9 := Tropic.Op.scaleMul q6 2 q3 (2 * q3) 1 2 rfl (Tropic.Op.castRow q6 2)
                                                                  have q10 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q9)
                                                                  have q15 := And.right (And.right (Settings.gaps z.toSettings))
                                                                  have q16 := @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (And.left q15)
                                                                  have q17 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => 2 * q3) fun h => q3 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                    (Tropic.Pack.spot (Nat.pow 7 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) 2))) 7 rfl rfl
                                                                  have q19 := fun (q1 : ¬0 < q4) => have q12 := (fun (q11 : ¬Tropic.Good q6 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 _ q4) q11) :); have q13 := (Iff.mp
                                                                    (@Tropic.Step.inv_good q6 _ q4 rfl _ _) (Classical.byContradiction q12) :); have q14 := (Tropic.Lin.plus _ _ _ _ _ q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                                    (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q7 q13) :); (Tropic.Lin.finish q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => 2 * q3) fun h => q3 }) true q3 true (Tropic.Pack.spot
                                                                                                                     (Nat.pow 7 1)) q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 1)
                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                     (Nat.pow 7 0)))) q14 1 q17 q16 :)
                                                                  exact Classical.byContradiction q19))
  obtain ⟨s,left,right,t⟩ := slot_exists (mul_pos r.1 pos)
    (mul_lt_mul_of_pos_right ab pos)
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right short pos.le)
    (div_pos hw p.log_pos)
  rw [← right] at lo hi
  have scale : share p s.a s.b = share p a b := by
    rw [share,left,right,mul_div_mul_right _ _ pos.ne']; rfl
  have e : w = s.t*p.log := by rw [t,div_mul_cancel₀ _ p.log_pos.ne']
  refine ⟨k,s,left,right,lo,?_,e,by rw [← scale,e,slot_share]⟩
  unfold Params.Extra
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := z.toParams
   let q3 := Params.loft q2
   let q4 := (Slot.a s)⁻¹
   let q5 := q2.toSettings
   let q6 := q5.bar
   let q7 := q6 ^ 2
   let q8 := Params.slotCap q2
   have q9 := And.right (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Params.ledge q2
   let q13 := Tropic.Step.one q11
   have q14 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q3 q13) (@Iff.refl _) q9
   let q15 := Tropic.Step.two q11
   have q16 := @Iff.mp _ (¬Tropic.Cmp q11 q15 (Scale.v q5.G) q13) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q5))
   have q17 := Tropic.Step.cmp_link q11 (Scale.v q5.sharp) (Scale.v q5.G) q13 (@And.right _ _ (@Settings.on_sharp q5)) (Tropic.Step.cmp_z _ _ _ _ q16)
   let q18 := Scale.v (Params.basic q2)
   have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q20 := Tropic.Op.inv q11 2
   let q21 := Tropic.Op.sub q11 q3 q13
   let q22 := Tropic.Op.sub q11 (Slot.t s) q3
   let q23 := Tropic.Op.sub q11 q4 q7
   let q24 := HB.a (Slot.I s)
   let q25 := 2 * q6
   let q26 := q25⁻¹
   let q27 := HB.b (Slot.I s)
   let q28 := Tropic.Op.sub q11 q27 q26
   let q29 := Tropic.Op.sub q11 q27 (2 * Slot.a s)
   let q30 := Params.floorWide q2
   let q31 := Scale.v (Params.bigger q2)
   let q32 := Tropic.Op.sub q11 q27 q24
   let q33 := Tropic.Op.sub q11 q27 q8
   let q34 := Tropic.Op.sub q11 q8 q13
   let q35 : (Tropic.Basis q11) := { base := 27, env := Tropic.fork q11 21 (Tropic.fork q11 10 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q13) fun h => q3) (Tropic.fork q11 2 (fun h => Tropic.Step.cost q11 q18)
                                       (Tropic.fork q11 3 (fun h => q18) fun h => q20))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q12) (Tropic.fork q11 6 (fun h => Tropic.Step.cost q11 q12) fun h => q21)) (Tropic.fork q11 8 (fun h =>
                                       Tropic.Op.sub q11 w (q12 ^ 2)) (Tropic.fork q11 9 (fun h => q12 ^ 2) fun h => w)))) (Tropic.fork q11 15 (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => HPrime.log p) fun h => Tropic.Op.inv q11
                                       (HPrime.log p)) (Tropic.fork q11 13 (fun h => w / HPrime.log p) (Tropic.fork q11 14 (fun h => 1 / 2) fun h => Tropic.Op.sub q11 (1 / 2) (HPrime.log p)))) (Tropic.fork q11 18 (Tropic.fork q11 16
                                       (fun h => q22) (Tropic.fork q11 17 (fun h => Slot.t s) fun h => Tropic.Op.sub q11 (Slot.t s) (w / HPrime.log p))) (Tropic.fork q11 19 (fun h => q23) (Tropic.fork q11 20 (fun h => q7) fun h => q4)))))
                                       (Tropic.fork q11 32 (Tropic.fork q11 26 (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q6) fun h => q24) (Tropic.fork q11 24 (fun h => q25) (Tropic.fork q11 25 (fun h => q26) fun h => q28)))
     (Tropic.fork q11 29 (Tropic.fork q11 27 (fun h => q27) (Tropic.fork q11 28 (fun h => 2 * Slot.a s) fun h => q29)) (Tropic.fork q11 30 (fun h => HPrime.num p) (Tropic.fork q11 31 (fun h => Slot.b s * HPrime.num p) fun h => q8))))
     (Tropic.fork q11 38 (Tropic.fork q11 35 (Tropic.fork q11 33 (fun h => Tropic.Step.cost q11 q8) (Tropic.fork q11 34 (fun h => q30) fun h => Tropic.Step.cost q11 q30)) (Tropic.fork q11 36 (fun h => Tropic.Step.cost q11 q3)
     (Tropic.fork q11 37 (fun h => q31) fun h => Tropic.Step.cost q11 q31))) (Tropic.fork q11 41 (Tropic.fork q11 39 (fun h => 2) (Tropic.fork q11 40 (fun h => Tropic.Op.sub q11 2 (HPrime.num p)) fun h => q32)) (Tropic.fork q11 42 (fun h =>
     Tropic.Op.sub q11 q26 (Slot.b s * HPrime.num p)) (Tropic.fork q11 43 (fun h => q33) fun h => q34))))) }
   have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl)
   have q37 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q11 q12 q18) _ q36
   have q38 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q35 2 _ 27 rfl rfl) (@Tropic.Mag.rightMark q11 _ q12 q18 (@Tropic.Mag.rootMark q11 _))
   let q39 := Scale.v q5.u
   have q40 := @Iff.mp _ (¬Tropic.Cmp q11 q39 q18 q13) (@Iff.refl _) (@And.left _ _ (@Params.gaps_basic q2))
   have q41 := Tropic.spot_intro q11 q35 2 (Tropic.Step.cost q11 q18) 27 rfl rfl
   have q42 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 q12 q18)
   have q43 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q11 q35 3 q18 27 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q11 q18) (Tropic.Step.cmp_z _ _ _ _ q40) q42
   have q45 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q11 2)
   have q46 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q35 4 q20 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ q45
   have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q35 _ (@Tropic.Lin.radd q11 q35 q21 _ (@Tropic.spot_intro q11 q35 7 q21 27 rfl rfl) q13 _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) q3 _
     (Tropic.spot_intro q11 q35 1 q3 27 rfl rfl) (@Tropic.Op.subRow q11 q3 q13))) _ (Tropic.Lin.rzNeg _ _ _ q46)
   have q49 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q36) 2
   have q50 := And.left (@And.right _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
   have q51 := @Iff.mp _ (¬Tropic.Cmp q11 q18 q12 q13) (@Iff.refl _) q50
   have q52 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q11 q35 5 q12 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q35 9 _ 27 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q51)
   have q53 := Tropic.Mag.ofUnit _ _ q12 _ q52
   have q54 := Tropic.spot_intro q11 q35 11 (HPrime.log p) 27 rfl rfl
   have q55 := Tropic.spot_intro q11 q35 12 (Tropic.Op.inv q11 (HPrime.log p)) 27 rfl rfl
   have q57 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q11 q13 2) (Tropic.Op.oneRow q11)
   have q58 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q35 14 (1 / 2) 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 4 q20 27 rfl rfl) _ _ q57
   have q59 := Tropic.Lin.rzPlus _ _ _ q58 _ (@Tropic.Lin.radd q11 q35 _ _ (@Tropic.spot_intro q11 q35 15 _ 27 rfl rfl) _ _ q54 _ _ (Tropic.spot_intro q11 q35 14 (1 / 2) 27 rfl rfl) (@Tropic.Op.subRow q11 _ _))
   have q60 := Tropic.spot_intro q11 q35 15 (Tropic.Op.sub q11 (1 / 2) (HPrime.log p)) 27 rfl rfl
   have q61 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q11 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
   have q65 := fun (q56 : ¬Tropic.Promo q11 true q20 (HPrime.log p)) => have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q54 q56) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q60 q61) :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q59) _ q62 :);
     (Tropic.Lin.finish q11 q35 true q20 true (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.spot_intro q11 q35 4 q20 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 14)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 27 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))))) q63 0 (@Tropic.checked q11 q35 _ 27 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q45) :)
   have q66 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q65)
   have q69 := fun (q67 : Tropic.Good q11 false false q20) => Tropic.Op.scalePos _ _ _ _ q45 (Tropic.Step.of_zero _ _ true q67)
   have q70 := Tropic.Mag.ofInv _ _ _ _ q54 _ _ q55 rfl (Tropic.Step.cmp_link _ q15 _ _ q66 q69)
   have q71 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q70)
   have q72 := Tropic.spot_intro q11 q35 13 (w / HPrime.log p) 27 rfl rfl
   let q74 := Tropic.Step.zero q11
   have q76 := fun (q73 : Tropic.Good q11 false false w) => @Iff.mp (0 < w) (¬Tropic.Good q11 true true w) (Tropic.Op.ltNot q11 q74 w) hw (Tropic.Step.of_zero q11 w true q73)
   have q79 := fun (q77 : Tropic.Good q11 false false (Tropic.Op.inv q11 (HPrime.log p))) => Tropic.Step.cmp_link _ q15 _ _ q66 q69 (@Iff.mp _ _ (@Tropic.Step.inv_good q11 _ _ rfl _ _) q77)
   have q80 := Tropic.Step.prod_nz q11 w (Tropic.Op.inv q11 (HPrime.log p)) (w / HPrime.log p) (Tropic.Op.divRow q11 w (HPrime.log p)) q76 q79
   have q81 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q35 10 w 27 rfl rfl) _ _ q55 _ _ q72 (Tropic.Op.divRow q11 w (HPrime.log p)) q80
   have q82 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q35 6 _ 27 rfl rfl) (Tropic.Mag.rootMark q11 q12)
   have q83 := Tropic.Mag.ofUnit _ _ q12 _ q81
   have q84 := Tropic.Mag.times _ _ _ _ q82 2
   have q85 := Tropic.Mag.plus _ _ _ _ q71 _ (Tropic.Mag.plus _ _ _ _ q83 _ q84)
   have q86 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q53) _ q85
   have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q11 q35 _ q58 2) _ (@Tropic.Lin.rzTimes q11 q35 _ (@Tropic.Lin.radd q11 q35 _ _ q60 _ _ q54 _ _ (Tropic.spot_intro q11 q35 14 (1 / 2) 27 rfl rfl) (@Tropic.Op.subRow q11 _ _)) 2)
   have q89 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q88)
   have q91 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (@Tropic.Lin.ofGood q11 q35 _ q13 _ _ _ q60 q61) 2
   have q94 := fun (q87 : ¬Tropic.Cmp q11 q15 q13 (HPrime.log p)) => have q90 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q54 q87) 2 :);
     have q92 := (Tropic.Lin.plus _ _ _ _ _ q89 _ (Tropic.Lin.plus _ _ _ _ _ q90 _ q91) :); (Tropic.Lin.finish q11 q35 true q13 true (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                               (Tropic.Pack.spot (Nat.pow 27 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                               (Nat.pow 27 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 27 14)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) 2) (Tropic.Pack.times
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) 2))) q92 0 (@Tropic.checked q11 q35 _ 27 rfl rfl) (Tropic.Step.pos_one q11) :)
   have q95 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ q54 (Classical.byContradiction q94) q17 (Tropic.Mag.twoMark q11 q12)
   have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 q35 q12 _ (@Tropic.Mag.weak q11 q35 q12 q15 q12 _ (Tropic.spot_intro q11 q35 5 q12 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q35 6 _ 27 rfl rfl) (@Tropic.Step.cost_lb q11 q12)
     (Tropic.Step.cmp_z _ _ _ _ q51) (@Tropic.Mag.twoMark q11 q12)) 2) _ q95
   have q99 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q35 _ (@Tropic.Lin.radd q11 q35 q22 _ (@Tropic.spot_intro q11 q35 16 q22 27 rfl rfl) q3 _ (Tropic.spot_intro q11 q35 1 q3 27 rfl rfl) _ _
     (@Tropic.spot_intro q11 q35 17 _ 27 rfl rfl) (@Tropic.Op.subRow q11 _ q3))) _ (@Tropic.Lin.radd q11 q35 _ _ (@Tropic.spot_intro q11 q35 18 _ 27 rfl rfl) _ _ q72 _ _ (@Tropic.spot_intro q11 q35 17 _ 27 rfl rfl)
     (@Tropic.Op.subRow q11 _ _))
   have q100 := Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzPlus _ _ _ q99 _ q47)
   have q104 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzNeg q11 q35 _ (@Tropic.Lin.radd q11 q35 q23 _ (@Tropic.spot_intro q11 q35 19 q23 27 rfl rfl) q7 _ (Tropic.spot_intro q11 q35 20 q7 27 rfl rfl) q4 _
     (@Tropic.spot_intro q11 q35 21 q4 27 rfl rfl) (@Tropic.Op.subRow q11 q4 q7)))
   have q110 := fun (q106 : Tropic.Good q11 false false q24) => have q107 := (Iff.mpr (Tropic.Step.inv_good q11 q24 q4 rfl false false) q106 :); have q108 := (Iff.mp (Tropic.Step.inv_good q11 q24 q4 rfl true true)
     (Tropic.Step.of_zero q11 q4 true q107) :); (@Iff.mp (0 < q24) (¬Tropic.Good q11 true true q24) (Tropic.Op.ltNot q11 q74 q24) (HB.a_pos (Slot.I s)) q108 :)
   have q111 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 21 q4 27 rfl rfl) rfl q110
   have q112 := Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q111)
   have q113 := Tropic.Mag.ofUnit _ _ q31 _ q36
   have q114 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v (Params.d q2)) q6 q13) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
   have q115 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q11 q35 22 q6 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 20 q7 27 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q114)
   have q116 := Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q115)
   have q120 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q5)))
   have q121 := @Iff.mp (0 < q6) (¬Tropic.Good q11 true true q6) (Tropic.Op.ltNot q11 q74 q6) q120
   have q123 := fun (q117 : ¬Tropic.Promo q11 true q6 q25) => have q118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q35 24 q25 27 rfl rfl) q117 :); have q119 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q35 _ q6 _
     (@Tropic.Lin.rscale q11 q35 q25 _ (Tropic.spot_intro q11 q35 24 q25 27 rfl rfl) q6 _ (Tropic.spot_intro q11 q35 22 q6 27 rfl rfl) 1 2 (@Tropic.Op.scaleMul q11 _ q6 q25 1 2 rfl (Tropic.Op.castRow q11 2)))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 24))) q118 :); (Tropic.Lin.finish q11 q35 true q6 true (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.spot_intro q11 q35 22 q6 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                     (Tropic.Pack.spot (Nat.pow 27 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 22)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24)))) q119 1
                                                     (@Tropic.checked q11 q35 _ 27 rfl rfl) q121 :)
   have q124 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q123)
   have q125 := Tropic.Step.cmp_link _ q15 _ _ q124 (Tropic.Step.cmp_z _ _ _ _ q114)
   have q126 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q35 24 q25 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 25 q26 27 rfl rfl) rfl q125
   have q129 := fun (q127 : Tropic.Good q11 false false q7) => Tropic.Step.cmp_z _ _ _ _ q114 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 q6 q7 1 rfl) q127)
   have q131 := Tropic.Mag.ofUnit _ _ q31 _ q126
   have q135 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q11 q35 _ (@Tropic.Lin.radd q11 q35 q32 _ (@Tropic.spot_intro q11 q35 41 q32 27 rfl rfl) q24 _ (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) q27 _
     (Tropic.spot_intro q11 q35 27 q27 27 rfl rfl) (@Tropic.Op.subRow q11 q27 q24))) 2
   have q136 := Tropic.spot_intro q11 q35 28 (2 * Slot.a s) 27 rfl rfl
   have q137 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q35 29 q29 27 rfl rfl) _ _ q136 _ _ (Tropic.spot_intro q11 q35 27 q27 27 rfl rfl) (Tropic.Op.subRow q11 q27 (2 * Slot.a s))
   have q138 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q35 _ (@Tropic.Lin.rscale q11 q35 _ _ (@Tropic.spot_intro q11 q35 28 _ 27 rfl rfl) q24 _ (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q11 _ q24 _ 1 2 rfl (Tropic.Op.castRow q11 2)))) _ q137
   have q139 := Tropic.Lin.ofZero _ _ true q29 _ (Tropic.Lin.rzPlus _ _ _ q135 _ q138)
   have q143 := fun (q141 : ¬Tropic.Good q11 true false q32) => Iff.mp (Tropic.Op.ltNot q11 q24 q27) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q27 q24) (@Tropic.Step.sign_cover q11 q32 q141))
   have q144 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q11 q35 41 q32 27 rfl rfl) (Classical.byContradiction q143)
   have q145 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 41)) q144 2
   have q149 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q35 _ (@Tropic.Lin.radd q11 q35 _ _ (@Tropic.spot_intro q11 q35 42 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q35 31 _ 27 rfl rfl) q26 _
     (Tropic.spot_intro q11 q35 25 q26 27 rfl rfl) (@Tropic.Op.subRow q11 q26 _)) _ (@Tropic.Lin.radd q11 q35 q28 _ (Tropic.spot_intro q11 q35 26 q28 27 rfl rfl) q26 _ (Tropic.spot_intro q11 q35 25 q26 27 rfl rfl) q27 _
     (Tropic.spot_intro q11 q35 27 q27 27 rfl rfl) (@Tropic.Op.subRow q11 q27 q26))) _ (@Tropic.Lin.rzPlus q11 q35 _ (@Tropic.Lin.rscale q11 q35 _ _ q136 q24 _ (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q11 _ q24 _ 1 2 rfl (Tropic.Op.castRow q11 2))) _ (@Tropic.Lin.rzNeg q11 q35 _ q137))
   have q152 := fun (q150 : ¬Tropic.Good q11 true false q4) => @Iff.mp (0 < q24) (¬Tropic.Good q11 true true q24) (Tropic.Op.ltNot q11 q74 q24) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q11 q24 q4 rfl true true)
     (@Tropic.Step.sign_cover q11 q4 q150))
   have q153 := Iff.mp (Tropic.Step.inv_good q11 q24 q4 rfl true false) (Classical.byContradiction q152)
   have q154 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) q153
   have q155 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 23)) q154 2
   have q156 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q149) _ q155
   have q157 := Tropic.spot_intro q11 q35 31 (Slot.b s * HPrime.num p) 27 rfl rfl
   have q159 := Tropic.spot_intro q11 q35 30 (HPrime.num p) 27 rfl rfl
   have q161 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q11 q35 _ (@Tropic.Lin.rscale q11 q35 _ _ (@Tropic.spot_intro q11 q35 39 _ 27 rfl rfl) q13 _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) 1 2 (Tropic.Op.castRow q11 2)) _
     (@Tropic.Lin.radd q11 q35 _ _ (@Tropic.spot_intro q11 q35 40 _ 27 rfl rfl) _ _ q159 _ _ (@Tropic.spot_intro q11 q35 39 _ 27 rfl rfl) (@Tropic.Op.subRow q11 _ _)))
   have q162 := Tropic.spot_intro q11 q35 40 (Tropic.Op.sub q11 2 (HPrime.num p)) 27 rfl rfl
   have q163 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 2 (HPrime.num p))) (Tropic.Op.leSub q11 2 (HPrime.num p)) (HPrime.num_two_le p)
   have q166 := fun (q160 : ¬Tropic.Promo q11 true q13 (HPrime.num p)) => have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q159 q160) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 40))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q162 q163) :); (Tropic.Lin.finish q11 q35 true q13 true (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 39)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 27 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 40)) (Tropic.Pack.spot (Nat.pow 27 30)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 39))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 27 40))))) (Tropic.Lin.plus _ _ _ _ _ q161 _ q164) 1 (@Tropic.checked q11 q35 _ 27 rfl rfl)
                                                                                              (Tropic.Step.pos_one q11) :)
   have q167 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q166)
   have q168 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q31 q39) q8) q30) q18) q3)
   have q169 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q168)
   have q170 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q169)
   have q171 := Tropic.Mag.weak _ _ _ _ _ _ q159 _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) (@Rooted.prime_small _ qi1 _ hp) (Tropic.Step.cmp_link _ q15 _ _ q167 q17) (Tropic.Mag.rightMark _ _ _ _ q170)
   have q174 := @Iff.mp _ (Tropic.Good q11 true true q29) (Tropic.Op.leSub q11 q27 (2 * Slot.a s)) (Params.b_le s)
   have q175 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q11 q35 29 q29 27 rfl rfl) q174
   have q180 := fun (q178 : Tropic.Good q11 true true q32) => Iff.mp (Tropic.Op.ltNot q11 q24 q27) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q27 q24) q178)
   have q182 := fun (q172 : ¬Tropic.Promo q11 true q32 q27) => have q173 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q35 27 q27 27 rfl rfl) q172 :); have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 27))) q173 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))) q175 :); have q177 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q35 _ q32 _ (Tropic.Lin.rzPlus _ _ _ q135 _ q138)) _ q176 :);
     (Tropic.Lin.finish q11 q35 true q32 true (Tropic.Pack.spot (Nat.pow 27 41)) (Tropic.spot_intro q11 q35 41 q32 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 27 41)) (Tropic.Pack.spot (Nat.pow 27 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 27 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 23)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 29)) (Tropic.Pack.spot (Nat.pow 27 28))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 27 27)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))))) q177 1 (@Tropic.checked q11 q35 _ 27 rfl rfl) q180 :)
   have q183 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q182)
   have q187 := fun (q184 : Tropic.Good q11 false false q32) => have q185 := (@Iff.mpr _ (Tropic.Good q11 true true q32) (Tropic.Op.leSub q11 q27 q24) (Tropic.Step.of_zero _ _ true q184) :);
     (Iff.mp (Tropic.Op.ltNot q11 q24 q27) (HB.lt (Slot.I s)) q185 :)
   have q188 := Tropic.Step.prod_nz q11 q27 (HPrime.num p) (Slot.b s * HPrime.num p) rfl (Tropic.Step.cmp_link _ q15 _ _ q183 q187) (Tropic.Step.cmp_link _ q15 _ _ q167 q17)
   have q189 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q35 27 q27 27 rfl rfl) _ _ q159 _ _ q157 rfl q188
   have q190 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q31 q39) q8) q30) q18) q3) _ q189
   have q191 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q35 _ _ q126) _ q190
   have q192 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q35 _ _ (@Tropic.Mag.ofUnit q11 q35 _ _ (Tropic.Mag.negUnit _ _ _ q111)) _ (@Tropic.Mag.ofUnit q11 q35 _ _ (Tropic.Mag.negUnit _ _ _ q115))) _
     (Tropic.Mag.plus _ _ _ _ q171 _ q191)
   have q194 := Tropic.Lin.ofZero _ _ true q25 _ (@Tropic.Lin.rzNeg q11 q35 _ (@Tropic.Lin.rscale q11 q35 q25 _ (Tropic.spot_intro q11 q35 24 q25 27 rfl rfl) q6 _ (Tropic.spot_intro q11 q35 22 q6 27 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q11 _ q6 q25 1 2 rfl (Tropic.Op.castRow q11 2))))
   have q197 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q123)
   have q199 := fun (q193 : ¬Tropic.Cmp q11 q15 q25 q6) => have q195 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q35 22 q6 27 rfl rfl) q193 :); have q196 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 22))) q195 2 :); (Tropic.Lin.finish q11 q35 true q25 true (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.spot_intro q11 q35 24 q25 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 27 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 22)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))) 2))
                                     (Tropic.Lin.plus _ _ _ _ _ q194 _ q196) 0 (@Tropic.checked q11 q35 _ 27 rfl rfl) q197 :)
   have q200 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q31 q39) q8) q30) q18) q3)
   have q201 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q35 24 q25 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 22 q6 27 rfl rfl) (Classical.byContradiction q199) q125 q200
   have q206 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q11 q35 29 q29 27 rfl rfl) q174
   have q209 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q182)
   have q211 := fun (q203 : ¬Tropic.Cmp q11 q15 q27 q24) => have q204 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) q203 :); have q205 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 23))) q204 2 :); have q207 := (Tropic.Lin.plus _ _ _ _ _ q205 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))) q206 :); have q208 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q11 q35 _ q27 _ q138) _ q207 :); (Tropic.Lin.finish q11 q35 true q27 true (Tropic.Pack.spot (Nat.pow 27 27)) (Tropic.spot_intro q11 q35 27 q27 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 23)) 2)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 29)) (Tropic.Pack.spot (Nat.pow 27 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))))) (Tropic.Pack.plus
                                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))))) q208 0
                                                             (@Tropic.checked q11 q35 _ 27 rfl rfl) q209 :)
   have q212 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q35 27 q27 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) (Classical.byContradiction q211) (Tropic.Step.cmp_link _ q15 _ _ q183 q187) q200
   have q214 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q35 _ (@Tropic.Lin.radd q11 q35 q28 _ (Tropic.spot_intro q11 q35 26 q28 27 rfl rfl) q26 _ (Tropic.spot_intro q11 q35 25 q26 27 rfl rfl) q27 _
     (Tropic.spot_intro q11 q35 27 q27 27 rfl rfl) (@Tropic.Op.subRow q11 q27 q26))) _ q138
   have q216 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q35 24 q25 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 22 q6 27 rfl rfl) (Classical.byContradiction q199) q125 (Tropic.Mag.twoMark q11 q31)
   have q219 := fun (q217 : Tropic.Good q11 false false q26) => Tropic.Step.cmp_link _ q15 _ _ q124 (Tropic.Step.cmp_z _ _ _ _ q114) (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q25 q26 rfl _ _) q217)
   have q229 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q11 q35 29 q29 27 rfl rfl) q174
   have q233 := fun (q231 : Tropic.Good q11 true true q26) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q123) (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q25 q26 rfl _ _) q231)
   have q240 := @Iff.mp _ (¬Tropic.Cmp q11 q39 q8 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
   have q241 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q35 _ _ q36) _ (@Tropic.Mag.plus q11 q35 _ _ (@Tropic.Mag.marked q11 q35 _ q8 _ (@Tropic.spot_intro q11 q35 33 _ 27 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ q8
     (Tropic.Mag.leftMark _ _ _ _ q169))) _ (@Tropic.Mag.weak q11 q35 _ q15 q8 _ (Tropic.spot_intro q11 q35 32 q8 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q35 33 _ 27 rfl rfl) (@Tropic.Step.cost_lb q11 q8)
     (@Tropic.Step.cmp_z q11 q39 q8 q13 q240) q200))
   have q242 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 32 q8 27 rfl rfl) q240 q17 _ q241 (@Tropic.checked q11 q35 _ 27 rfl rfl)
   have q243 := @Iff.mp _ (¬Tropic.Cmp q11 q8 q30 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
   have q244 := @Iff.mp _ (¬Tropic.Cmp q11 q39 q30 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
   have q245 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q11 q35 34 q30 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q35 35 _ 27 rfl rfl) (Tropic.Step.cost_lb q11 q30) (Tropic.Step.cmp_z _ _ _ _ q244) q200
   have q246 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 q35 _ q30 _ (@Tropic.spot_intro q11 q35 35 _ 27 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ q30 q169)) _ q245
   have q247 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q35 _ _ q36) _ q246
   have q248 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 34 q30 27 rfl rfl) q243 q17 _ q247 (@Tropic.checked q11 q35 _ 27 rfl rfl)
   have q250 := @Iff.mp _ (¬Tropic.Cmp q11 q30 q18 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.ledge_gaps q2)))
   have q251 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q35 _ _ q36) _ (@Tropic.Mag.plus q11 q35 _ _ (@Tropic.Mag.marked q11 q35 _ q18 _ q41 (@Tropic.Mag.rightMark q11 _ _ q18 (Tropic.Mag.leftMark _ _ _ _ q168))) _
     (@Tropic.Mag.weak q11 q35 _ q15 q18 _ (Tropic.spot_intro q11 q35 3 q18 27 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q11 q18) (Tropic.Step.cmp_z _ _ _ _ q40) q200))
   have q252 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 3 q18 27 rfl rfl) q250 q17 _ q251 (@Tropic.checked q11 q35 _ 27 rfl rfl)
   have q253 := @Iff.mp _ (¬Tropic.Cmp q11 q18 q3 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.loft_gaps q2)))
   have q254 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q35 _ _ q36) _ (@Tropic.Mag.plus q11 q35 _ _ (@Tropic.Mag.marked q11 q35 _ q3 _ (@Tropic.spot_intro q11 q35 36 _ 27 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ q3 q168)) _
     (@Tropic.Mag.weak q11 q35 _ q15 q3 _ (Tropic.spot_intro q11 q35 1 q3 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q35 36 _ 27 rfl rfl) (@Tropic.Step.cost_lb q11 q3) (Tropic.Step.cmp_z _ _ _ _ q14) q200))
   have q255 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 1 q3 27 rfl rfl) q253 q17 _ q254 (@Tropic.checked q11 q35 _ 27 rfl rfl)
   have q257 := @Iff.mp _ (¬Tropic.Cmp q11 q3 q31 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.loft_gaps q2)))
   have q258 := @Iff.mp _ (¬Tropic.Cmp q11 q18 q31 q13) (@Iff.refl _) (@And.left _ _ (@Params.gaps_bigger q2))
   have q259 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q11 q35 37 q31 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q35 38 _ 27 rfl rfl) (Tropic.Step.cost_lb q11 q31) (Tropic.Step.cmp_z _ _ _ _ q258) q200
   have q260 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 q35 _ q31 _ (@Tropic.spot_intro q11 q35 38 _ 27 rfl rfl) (@Tropic.Mag.leftMark q11 _ q31 q39 q170)) _ q259
   have q261 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q35 _ _ q36) _ q260
   have q262 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 37 q31 27 rfl rfl) q257 q17 _ q261 (@Tropic.checked q11 q35 _ 27 rfl rfl)
   have q266 := Tropic.spot_intro q11 q35 42 (Tropic.Op.sub q11 q26 (Slot.b s * HPrime.num p)) 27 rfl rfl
   have q267 := Tropic.Op.leSub q11 q26 (Slot.b s * HPrime.num p)
   have q268 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 q26 (Slot.b s * HPrime.num p))) q267 hi
   have q286 := fun (q105 : Tropic.Cmp q11 q15 q7 q4) => have q130 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q35 20 q7 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 21 q4 27 rfl rfl) q105 q129 (Tropic.Mag.twoMark q11 q31) :);
     have q132 := (Tropic.Mag.plus _ _ _ _ q116 _ (Tropic.Mag.plus _ _ _ _ q131 _ q130) :); have q133 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q113 _ q112) _ q132 :); have q202 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q11 q35 _ q15 q7 _ (Tropic.spot_intro q11 q35 20 q7 27 rfl rfl) q4 _ (Tropic.spot_intro q11 q35 21 q4 27 rfl rfl) q105 q129 (@Tropic.Mag.twoMark q11 _)) _ q201 :); have q224 := (fun
     (q215 : Tropic.Cmp q11 q15 q26 q24) => have q220 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q35 25 q26 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) q215 q219 (Tropic.Mag.twoMark q11 q31) :);
     have q221 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q131 _ q130) _ (Tropic.Mag.plus _ _ _ _ q216 _ q220) :); have q222 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q35 q31 _ q113 _
     (@Tropic.Mag.plus q11 q35 q31 _ q112 _ q116)) _ q221 :); have q223 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 22 q6 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@And.right _ _ (@Params.gaps_bigger q2))) q17 _ q222 (@Tropic.checked q11 q35 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q223 :) :); have q225 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) q224 :); have q226 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23))) q225 2 :); have q227 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q26 _ q214) _ q226 :); have q235 := (fun (q213 : ¬Tropic.Cmp q11 q15 q26 q28) => have q228 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q11 q35 26 q28 27 rfl rfl) q213 :);
     have q230 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 26)) q228 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))) q229 :); (Tropic.Lin.finish q11 q35 true q26 true (Tropic.Pack.spot (Nat.pow 27 25))
     (Tropic.spot_intro q11 q35 25 q26 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 26)) (Tropic.Pack.spot (Nat.pow 27 25)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 27 23)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 29)) (Tropic.Pack.spot (Nat.pow 27 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27)))))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 23))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))))) (Tropic.Lin.plus _ _ _ _ _ q227 _ q230) 0
     (@Tropic.checked q11 q35 _ 27 rfl rfl) q233 :) :); have q236 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q35 25 q26 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 26 q28 27 rfl rfl) (Classical.byContradiction q235) q219 q200 :);
     have q264 := (fun (q158 : Tropic.Cmp q11 q15 q28 (Slot.b s * HPrime.num p)) => have q237 := (Tropic.Mag.plus _ _ _ _ q236 _ (@Tropic.Mag.weak q11 q35 _ q15 q28 _ (Tropic.spot_intro q11 q35 26 q28 27 rfl rfl) _ _ q157 q158
     (@Tropic.Step.cmp_link q11 q15 q26 q28 (Classical.byContradiction q235) q219) q200) :); have q238 := (Tropic.Mag.plus _ _ _ _ q202 _ (Tropic.Mag.plus _ _ _ _ q212 _ q237) :); have q239 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 22 q6 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger q2))) q17 _ (Tropic.Mag.plus _ _ _ _ q192 _ q238)
     (@Tropic.checked q11 q35 _ 27 rfl rfl) :); have q249 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q239 q242) q248 :); have q256 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q249 q252) q255 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q256 q262) :) :); have q274 := (fun (q271 : Tropic.Good q11 true false q28) => have q272 := (Tropic.Step.sign_zero _ _ q271 (@Iff.mp _ _ (@Tropic.Op.leSub q11 q27 q26) lo) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q235) q219 q272 :) :); have q276 := (fun (q148 : ¬Tropic.Cmp q11 q15 q28 q29) => have q265 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q11 q35 29 q29 27 rfl rfl) q148 :); have q269 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 42))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q266 q268) (Tropic.Pack.spot
     (Nat.pow 27 29)) q265 :); have q270 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 31))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q157 q264) _ q269 :); (Tropic.Lin.finish q11 q35 true q28 false
     (Tropic.Pack.spot (Nat.pow 27 26)) (Tropic.spot_intro q11 q35 26 q28 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 42))
     (Tropic.Pack.spot (Nat.pow 27 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 26)) (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 23)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 29)) (Tropic.Pack.spot (Nat.pow 27 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 23)) 2)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 31))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 42))) (Tropic.Pack.spot (Nat.pow 27 29))))) (Tropic.Lin.plus _ _ _ _ _ q156 _ q270) 0
     (@Tropic.checked q11 q35 _ 27 rfl rfl) q274 :) :); have q277 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q235) q219 :); have q279 := (fun (q147 : Tropic.Good q11 true false q29) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q276) q277 (Tropic.Step.sign_zero _ _ q147 q174) :); have q281 := (fun (q134 : ¬Tropic.Cmp q11 q15 q29 q27) => have q140 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q11 q35 27 q27 27 rfl rfl) q134 :); have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))) q140 _ q145 :); (Tropic.Lin.finish q11 q35 true q29 false (Tropic.Pack.spot
     (Nat.pow 27 29)) (Tropic.spot_intro q11 q35 29 q29 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 41)) (Tropic.Pack.spot
     (Nat.pow 27 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 27 23)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 29)) (Tropic.Pack.spot (Nat.pow 27 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27)))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 41)) 2))) (Tropic.Lin.plus _ _ _ _ _ q139 _ q146) 0 (@Tropic.checked q11 q35 _ 27 rfl rfl) q279 :) :);
     have q282 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q276) q277 :); have q283 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q35 29 q29 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 27 q27 27 rfl rfl)
     (Classical.byContradiction q281) q282 (Tropic.Mag.twoMark q11 q31) :); have q284 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q283 _ q216) _ (@Tropic.Mag.plus q11 q35 q31 _ (@Tropic.Mag.weak q11 q35 q31 q15 q27 _
     (Tropic.spot_intro q11 q35 27 q27 27 rfl rfl) q24 _ (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) (Classical.byContradiction q211) (Tropic.Step.cmp_link _ q15 _ _ q183 q187) (Tropic.Mag.twoMark q11 q31)) _
     (@Tropic.Mag.plus q11 q35 q31 _ (@Tropic.Mag.weak q11 q35 q31 q15 q26 _ (Tropic.spot_intro q11 q35 25 q26 27 rfl rfl) q28 _ (Tropic.spot_intro q11 q35 26 q28 27 rfl rfl) (Classical.byContradiction q235) q219
     (Tropic.Mag.twoMark q11 q31)) _ (@Tropic.Mag.weak q11 q35 q31 q15 q28 _ (Tropic.spot_intro q11 q35 26 q28 27 rfl rfl) q29 _ (Tropic.spot_intro q11 q35 29 q29 27 rfl rfl) (Classical.byContradiction q276) q277
     (Tropic.Mag.twoMark q11 q31)))) :); have q285 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 22 q6 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
     (@Params.gaps_bigger q2))) q17 _ (Tropic.Mag.plus _ _ _ _ q133 _ q284) (@Tropic.checked q11 q35 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q285 :)
   have q287 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q35 21 q4 27 rfl rfl) q286
   have q292 := fun (q290 : Tropic.Good q11 true true q7) => Tropic.Step.cmp_z _ _ _ _ q114 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 q6 q7 1 rfl) (@Tropic.Step.sign_zero q11 q7 (@Tropic.Step.pow_even q11 q6 q7 1 rfl) q290))
   have q294 := fun (q103 : ¬Tropic.Promo q11 false q7 q23) => have q288 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q35 19 q23 27 rfl rfl) q103 :); have q289 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 21))) q287 (Tropic.Pack.spot (Nat.pow 27 19)) q288 :); (Tropic.Lin.finish q11 q35 true q7 true (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.spot_intro q11 q35 20 q7 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 19)) (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))) (Tropic.Pack.spot (Nat.pow 27 19)))) (Tropic.Lin.plus _ _ _ _ _ q104 _ q289) 0
                                                                           (@Tropic.checked q11 q35 _ 27 rfl rfl) q292 :)
   have q295 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q294)
   have q296 := @Iff.mpr _ (Tropic.Good q11 true true q23) (Tropic.Op.leSub q11 q4 q7) (Tropic.Step.sign_cover _ _ q295)
   have q298 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q35 _ (@Tropic.Lin.radd q11 q35 q33 _ (@Tropic.spot_intro q11 q35 43 q33 27 rfl rfl) q8 _ (Tropic.spot_intro q11 q35 32 q8 27 rfl rfl) q27 _
     (Tropic.spot_intro q11 q35 27 q27 27 rfl rfl) (@Tropic.Op.subRow q11 q27 q8))) _ (@Tropic.Lin.rzNeg q11 q35 _ (@Tropic.Lin.rscale q11 q35 _ _ q136 q24 _ (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q11 _ q24 _ 1 2 rfl (Tropic.Op.castRow q11 2))))
   have q299 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q35 _ (@Tropic.Lin.radd q11 q35 q34 _ (Tropic.spot_intro q11 q35 44 q34 27 rfl rfl) q13 _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) q8 _
     (Tropic.spot_intro q11 q35 32 q8 27 rfl rfl) (@Tropic.Op.subRow q11 q8 q13))) _ (Tropic.Lin.rzNeg _ _ _ q46)
   have q300 := Tropic.Lin.rzPlus _ _ _ q298 _ (Tropic.Lin.rzPlus _ _ _ q137 _ q299)
   have q302 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q35 q31 _ (@Tropic.Mag.times q11 q35 q31 _ q113 2) _ (@Tropic.Mag.ofUnit q11 q35 q31 _ (@Tropic.Mag.negUnit q11 q35 _ q126))) _ (@Tropic.Mag.plus q11 q35 q31 _
     (@Tropic.Mag.strong q11 q35 q31 q39 q13 _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) q8 _ (Tropic.spot_intro q11 q35 32 q8 27 rfl rfl) q240 q17) _ (@Tropic.Mag.weak q11 q35 q31 q15 q6 _
     (Tropic.spot_intro q11 q35 22 q6 27 rfl rfl) q25 _ (Tropic.spot_intro q11 q35 24 q25 27 rfl rfl) q124 (Tropic.Step.cmp_z _ _ _ _ q114) (Tropic.Mag.twoMark q11 q31)))
   have q304 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzPlus q11 q35 _ (@Tropic.Lin.radd q11 q35 q34 _ (Tropic.spot_intro q11 q35 44 q34 27 rfl rfl) q13 _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) q8 _
     (Tropic.spot_intro q11 q35 32 q8 27 rfl rfl) (@Tropic.Op.subRow q11 q8 q13)) _ q46)
   have q307 := Tropic.Mag.weak _ _ _ _ _ _ q54 _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q5 p) hp) (Tropic.Step.cmp_link _ q15 _ _ q66 q69) (Tropic.Mag.rootMark q11 q39)
   have q310 := fun (q306 : Tropic.Cmp q11 q15 q8 q20) => have q308 := (Tropic.Mag.plus _ _ _ _ q307 _ (@Tropic.Mag.plus q11 q35 q39 _ (@Tropic.Mag.weak q11 q35 q39 q15 q20 _ (Tropic.spot_intro q11 q35 4 q20 27 rfl rfl) _ _ q54 q66 q69
     (@Tropic.Mag.twoMark q11 q39)) _ (@Tropic.Mag.weak q11 q35 q39 q15 q8 _ (Tropic.spot_intro q11 q35 32 q8 27 rfl rfl) q20 _ (Tropic.spot_intro q11 q35 4 q20 27 rfl rfl) q306 (@Tropic.Step.cmp_z q11 q39 q8 q13 q240)
     (@Tropic.Mag.twoMark q11 q39))) :); have q309 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 32 q8 27 rfl rfl) q240 q17 _ q308 (@Tropic.checked q11 q35 _ 27 rfl rfl) :);
     (Tropic.Mag.finish _ _ q309 :)
   have q311 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q35 4 q20 27 rfl rfl) q310
   have q312 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) q311 2
   have q315 := fun (q303 : ¬Tropic.Cmp q11 q15 q8 q34) => have q305 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q35 44 q34 27 rfl rfl) q303 :); have q313 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 44))) q305 _ q312 :); (Tropic.Lin.finish q11 q35 false q8 true (Tropic.Pack.spot (Nat.pow 27 32)) (Tropic.spot_intro q11 q35 32 q8 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 44)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 32)))) (Tropic.Pack.plus (Tropic.Pack.times
                                                            (Tropic.Pack.spot (Nat.pow 27 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 27 44))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) 2))) (Tropic.Lin.plus _ _ _ _ _ q304 _ q313) 0 (@Tropic.checked q11 q35 _ 27 rfl rfl)
                                                            (Tropic.Step.cmp_z _ _ _ _ q240) :)
   have q316 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q35 32 q8 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 44 q34 27 rfl rfl) (Classical.byContradiction q315) (Tropic.Step.cmp_z _ _ _ _ q240) (Tropic.Mag.twoMark q11 q31)
   have q320 := fun (q317 : Tropic.Good q11 false false q34) => have q318 := (@Iff.mpr _ (Tropic.Good q11 true true q34) (Tropic.Op.leSub q11 q8 q13) (Tropic.Step.of_zero _ _ true q317) :);
     (@Iff.mp (1 < q8) _ (Tropic.Op.ltNot q11 q13 q8) (And.left (Params.gaps_slotCap q2)) q318 :)
   have q323 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q35 26 q28 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 25 q26 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 27 q27 27 rfl rfl) (Tropic.Op.subRow q11 q27 q26)
   have q324 := Tropic.Lin.rzPlus _ _ _ q323 _ (@Tropic.Lin.rzPlus q11 q35 _ (@Tropic.Lin.rscale q11 q35 _ _ q136 q24 _ (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) 1 2 (@Tropic.Op.scaleMul q11 _ q24 _ 1 2 rfl (Tropic.Op.castRow q11 2))) _
     (@Tropic.Lin.rzNeg q11 q35 _ q137))
   have q326 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q113 2) _ (@Tropic.Mag.plus q11 q35 q31 _ (@Tropic.Mag.ofUnit q11 q35 q31 _ (@Tropic.Mag.negUnit q11 q35 _ q126)) _ (@Tropic.Mag.strong q11 q35 q31 q39 q13 _
     (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) q8 _ (Tropic.spot_intro q11 q35 32 q8 27 rfl rfl) q240 q17))
   have q332 := @Iff.mp _ (Tropic.Good q11 true true q28) (Tropic.Op.leSub q11 q27 q26) lo
   have q333 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q11 q35 26 q28 27 rfl rfl) q332
   have q342 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q11 q35 26 q28 27 rfl rfl) q332
   have q343 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26))) q342 _ q145
   have q353 := fun (q301 : Tropic.Cmp q11 q15 q34 q24) => have q321 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q35 44 q34 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) q301 q320 (Tropic.Mag.twoMark q11 q31) :);
     have q329 := (fun (q325 : Tropic.Cmp q11 q15 q24 q26) => have q327 := (Tropic.Mag.plus _ _ _ _ q326 _ (@Tropic.Mag.plus q11 q35 q31 _ (@Tropic.Mag.plus q11 q35 q31 _ (@Tropic.Mag.weak q11 q35 q31 q15 q6 _
     (Tropic.spot_intro q11 q35 22 q6 27 rfl rfl) q25 _ (Tropic.spot_intro q11 q35 24 q25 27 rfl rfl) q124 (Tropic.Step.cmp_z _ _ _ _ q114) (Tropic.Mag.twoMark q11 q31)) _ q316) _ (@Tropic.Mag.plus q11 q35 q31 _ q321 _
     (@Tropic.Mag.weak q11 q35 q31 q15 q24 _ (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) q26 _ (Tropic.spot_intro q11 q35 25 q26 27 rfl rfl) q325 q110 (Tropic.Mag.twoMark q11 q31)))) :); have q328 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 22 q6 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger q2))) q17 _ q327 (@Tropic.checked q11 q35 _ 27 rfl rfl) :);
     (Tropic.Mag.finish _ _ q328 :) :); have q330 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q35 25 q26 27 rfl rfl) q329 :); have q331 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q324)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))) q330 :); have q337 := (fun (q322 : ¬Tropic.Cmp q11 q15 q24 q29) => have q334 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q11 q35 29 q29 27 rfl rfl) q322 :);
     have q335 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26))) q333 (Tropic.Pack.spot (Nat.pow 27 29)) q334 :); (Tropic.Lin.finish q11 q35 true q24 true (Tropic.Pack.spot (Nat.pow 27 23))
     (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 26)) (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 23)) 2))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 29)) (Tropic.Pack.spot (Nat.pow 27 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26))) (Tropic.Pack.spot (Nat.pow 27 29)))) (Tropic.Lin.plus _ _ _ _ _ q331 _ q335) 1 (@Tropic.checked q11 q35 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q74 q24)
     (HB.a_pos (Slot.I s))) :) :); have q338 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 29 q29 27 rfl rfl) (Classical.byContradiction q337) q110
     (Tropic.Mag.twoMark q11 q31) :); have q346 := (fun (q344 : Tropic.Good q11 true false q29) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q337) q110 (Tropic.Step.sign_zero _ _ q344 q174) :); have q348 := (fun
     (q339 : ¬Tropic.Cmp q11 q15 q29 q26) => have q340 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q35 25 q26 27 rfl rfl) q339 :); have q341 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q35 _ q29 _
     (@Tropic.Lin.rzPlus q11 q35 _ (@Tropic.Lin.rzPlus q11 q35 _ q323 _ q135) _ q138)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))) q340 :); (Tropic.Lin.finish q11 q35 true q29 false (Tropic.Pack.spot (Nat.pow 27 29))
     (Tropic.spot_intro q11 q35 29 q29 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 26)) (Tropic.Pack.spot (Nat.pow 27 25)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 41)) (Tropic.Pack.spot (Nat.pow 27 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 27))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 23)) 2)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 29)) (Tropic.Pack.spot (Nat.pow 27 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 41)) 2))) (Tropic.Lin.plus _ _ _ _ _ q341 _ q343) 0 (@Tropic.checked q11 q35 _ 27 rfl rfl) q346 :) :);
     have q349 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q337) q110 :); have q350 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q35 29 q29 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 25 q26 27 rfl rfl)
     (Classical.byContradiction q348) q349 (Tropic.Mag.twoMark q11 q31) :); have q351 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q316 _ q321) _ (Tropic.Mag.plus _ _ _ _ q338 _ q350) :);
     have q352 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 22 q6 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_bigger q2))) q17 _
     (Tropic.Mag.plus _ _ _ _ q302 _ q351) (@Tropic.checked q11 q35 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q352 :)
   have q354 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q35 23 q24 27 rfl rfl) q353
   have q355 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23))) q354 2
   have q356 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q34 _ q300) _ q355
   have q358 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q11 q35 29 q29 27 rfl rfl) q174
   have q361 := fun (q359 : ¬Tropic.Good q11 true false q20) => Tropic.Op.scalePos _ _ _ _ q45 (Tropic.Step.sign_cover _ _ q359)
   have q362 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q11 q35 4 q20 27 rfl rfl) (Classical.byContradiction q361)
   have q363 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 4)) q362 2
   have q364 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))) q358 _ q363
   have q368 := fun (q366 : Tropic.Good q11 true true q34) => @Iff.mp (1 < q8) _ (Tropic.Op.ltNot q11 q13 q8) (And.left (Params.gaps_slotCap q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q11 q8 q13) q366)
   have q370 := fun (q297 : ¬Tropic.Promo q11 false q34 q33) => have q357 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q35 43 q33 27 rfl rfl) q297 :); have q365 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 27 43)) q357 _ q364 :); (Tropic.Lin.finish q11 q35 true q34 true (Tropic.Pack.spot (Nat.pow 27 44)) (Tropic.spot_intro q11 q35 44 q34 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 43)) (Tropic.Pack.spot (Nat.pow 27 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))))) (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 23)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 29)) (Tropic.Pack.spot (Nat.pow 27 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 44)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 32))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.spot (Nat.pow 27 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23))) 2))
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 43)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 2))))
                                         (Tropic.Lin.plus _ _ _ _ _ q356 _ q365) 0 (@Tropic.checked q11 q35 _ 27 rfl rfl) q368 :)
   have q371 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q370)
   have q372 := @Iff.mpr _ (Tropic.Good q11 true true q33) (Tropic.Op.leSub q11 q27 q8) (Tropic.Step.sign_cover _ _ q371)
   have q379 := Tropic.spot_intro q11 q35 18 (Tropic.Op.sub q11 (Slot.t s) (w / HPrime.log p)) 27 rfl rfl
   have q380 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q11 _ _) t)
   have q381 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q11 q35 4 q20 27 rfl rfl) (Classical.byContradiction q361)
   have q382 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 4)) q381 2
   have q383 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q379 q380) _ q382
   have q387 := fun (q385 : Tropic.Good q11 true true q21) => @Iff.mp (1 < q3) _ (Tropic.Op.ltNot q11 q13 q3) (@And.left _ _ (@Params.loft_gaps q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q3 q13) q385)
   have q393 := fun (q390 : Tropic.Good q11 false false q21) => have q391 := (@Iff.mpr _ (Tropic.Good q11 true true q21) (Tropic.Op.leSub q11 q3 q13) (Tropic.Step.of_zero _ _ true q390) :);
     (@Iff.mp (1 < q3) _ (Tropic.Op.ltNot q11 q13 q3) (And.left (Params.loft_gaps q2)) q391 :)
   have q397 := Tropic.spot_intro q11 q35 8 (Tropic.Op.sub q11 w (q12 ^ 2) :) 27 rfl rfl
   have q398 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 w (q12 ^ 2)) :) (@Tropic.Op.leSub q11 w _) w₂
   have q402 := fun (q395 : (¬Tropic.Cmp q11 q15 w (q12 ^ 2) :)) => have q396 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q11 q35 9 _ 27 rfl rfl) q395 :); have q399 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 9))) q396 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Lin.ofGood _ _ _ w _ _ _ q397 q398) :); have q400 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q35 _ w _
     (@Tropic.Lin.radd q11 q35 _ _ (@Tropic.spot_intro q11 q35 8 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q35 9 _ 27 rfl rfl) w _ (Tropic.spot_intro q11 q35 10 w 27 rfl rfl) (@Tropic.Op.subRow q11 w _))) _ q399 :);
     (Tropic.Lin.finish q11 q35 true w true (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro q11 q35 10 w 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot
        (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) q400 0
        (@Tropic.checked q11 q35 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q74 w) hw) :)
   have q403 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q35 10 w 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q35 9 _ 27 rfl rfl) (Classical.byContradiction q402) q76 (Tropic.Mag.twoMark q11 q12)
   have q417 := Tropic.Mag.weak _ _ _ _ _ _ q54 _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q5 p) hp) (Tropic.Step.cmp_link _ q15 _ _ q66 q69) (@Tropic.Mag.rightMark q11 _ q30 q39
     (@Tropic.Mag.leftMark q11 _ _ q8 (@Tropic.Mag.rootMark q11 _)))
   have q420 := Tropic.spot_intro q11 q35 33 (Tropic.Step.cost q11 q8) 27 rfl rfl
   have q421 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q30 q39) q8)
   have q422 := Tropic.Mag.marked _ _ _ _ _ q420 (Tropic.Mag.rightMark _ _ _ _ q421)
   have q423 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q30 q39) q8)
   have q424 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q11 q35 32 q8 27 rfl rfl) _ _ q420 (Tropic.Step.cost_lb q11 q8) (Tropic.Step.cmp_z _ _ _ _ q240) q423
   have q425 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q35 _ _ q36) _ (Tropic.Mag.plus _ _ _ _ q422 _ q424)
   have q426 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 32 q8 27 rfl rfl) q240 q17 _ q425 (@Tropic.checked q11 q35 _ 27 rfl rfl)
   have q427 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 q35 _ q30 _ (@Tropic.spot_intro q11 q35 35 _ 27 rfl rfl) (@Tropic.Mag.leftMark q11 _ q30 q39 (@Tropic.Mag.leftMark q11 _ _ q8 q421))) _ (@Tropic.Mag.weak q11 q35 _ q15 q30 _
     (Tropic.spot_intro q11 q35 34 q30 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q35 35 _ 27 rfl rfl) (Tropic.Step.cost_lb q11 q30) (Tropic.Step.cmp_z _ _ _ _ q244) q423)
   have q428 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q35 _ _ q36) _ q427
   have q429 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 34 q30 27 rfl rfl) q243 q17 _ q428 (@Tropic.checked q11 q35 _ 27 rfl rfl)
   have q431 := fun (q416 : Tropic.Cmp q11 q15 q18 q20) => have q418 := (Tropic.Mag.plus _ _ _ _ q417 _ (@Tropic.Mag.plus q11 q35 _ _ (@Tropic.Mag.weak q11 q35 _ q15 q20 _ (Tropic.spot_intro q11 q35 4 q20 27 rfl rfl) _ _ q54 q66 q69
     (@Tropic.Mag.twoMark q11 _)) _ (@Tropic.Mag.weak q11 q35 _ q15 q18 _ (Tropic.spot_intro q11 q35 3 q18 27 rfl rfl) q20 _ (Tropic.spot_intro q11 q35 4 q20 27 rfl rfl) q416 (Tropic.Step.cmp_z _ _ _ _ q40) (@Tropic.Mag.twoMark q11 _))) :);
     have q419 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 3 q18 27 rfl rfl) q250 q17 _ q418 (@Tropic.checked q11 q35 _ 27 rfl rfl) :);
     have q430 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q419 q426) q429 :); (Tropic.Mag.finish _ _ q430 :)
   have q432 := Tropic.Mag.strong _ _ (Tropic.Mag.join q11 q12 q18) _ _ _ (Tropic.spot_intro q11 q35 4 q20 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 3 q18 27 rfl rfl) q431 q69
   have q436 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 q35 _ q12 _ (@Tropic.spot_intro q11 q35 6 _ 27 rfl rfl) (@Tropic.Mag.leftMark q11 _ q12 q18 (@Tropic.Mag.rootMark q11 _))) _ (@Tropic.Mag.weak q11 q35 _ q15 q12 _
     (Tropic.spot_intro q11 q35 5 q12 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q35 6 _ 27 rfl rfl) (@Tropic.Step.cost_lb q11 q12) (Tropic.Step.cmp_z _ _ _ _ q51) q42)
   have q437 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 5 q12 27 rfl rfl) q51 q17 _ (Tropic.Mag.plus _ _ _ _ q37 _ q436) (@Tropic.checked q11 q35 _ 27 rfl rfl)
   have q439 := fun (q1 : ¬(Slot.t s ≤ q3 ∧ q4 ≤ q7 ∧ Slot.b s ≤ q8)) => have q374 := (fun (q102 : ¬Tropic.Good q11 true false q22) => have q373 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q11 _ q3) (@Tropic.Step.sign_cover q11 q22 q102))
     (And.intro q296 q372) :); (q1 q373 :) :); have q376 := (fun (q101 : Tropic.Promo q11 false q21 q22) => Tropic.Step.promo_sign _ _ _ _ q101 (Classical.byContradiction q374) :); have q377 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q11 q35 16 q22 27 rfl rfl) q376 :); have q378 := (Tropic.Lin.plus _ _ _ _ _ q100 (Tropic.Pack.spot (Nat.pow 27 16)) q377 :); have q389 := (fun (q98 : ¬Tropic.Cmp q11 q15 q21 (w / HPrime.log p)) =>
     have q384 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q72 q98) _ q383 :); (Tropic.Lin.finish q11 q35 true q21 true (Tropic.Pack.spot (Nat.pow 27 7))
     (Tropic.spot_intro q11 q35 7 q21 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot
     (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1)))))) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q378 _ q384) 0
     (@Tropic.checked q11 q35 _ 27 rfl rfl) q387 :) :); have q394 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q35 7 q21 27 rfl rfl) _ _ q72 (Classical.byContradiction q389) q393 (Tropic.Mag.twoMark q11 q12) :); have q407 := (fun
     (q48 : Tropic.Cmp q11 q15 q3 q21) => have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q35 1 q3 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 7 q21 27 rfl rfl) q48 (Tropic.Step.cmp_z _ _ _ _ q14)
     (Tropic.Mag.twoMark q11 q12) :); have q404 := (Tropic.Mag.plus _ _ _ _ q97 _ (Tropic.Mag.plus _ _ _ _ q394 _ q403) :); have q405 := (Tropic.Mag.plus _ _ _ _ q86 _ (Tropic.Mag.plus _ _ _ _ q96 _ q404) :);
     have q406 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q35 0 q13 27 rfl rfl) _ _ (Tropic.spot_intro q11 q35 1 q3 27 rfl rfl) q14 q17 _ q405 (@Tropic.checked q11 q35 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q406 :) :);
     have q408 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q35 7 q21 27 rfl rfl) q407 :); have q414 := (fun (q44 : ¬Tropic.Cmp q11 q15 q3 q20) => have q409 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q11 q35 4 q20 27 rfl rfl) q44 :); have q410 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 4)) q409 2 :); have q411 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 7)) q408 _ q410 :);
     have q412 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q47) _ q411 :); (Tropic.Lin.finish q11 q35 false q3 false (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q11 q35 1 q3 27 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 27 4)) 2))) q412 0 (@Tropic.checked q11 q35 _ 27 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q14) :) :); have q415 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q35 1 q3 27 rfl rfl) _ _
     (Tropic.spot_intro q11 q35 4 q20 27 rfl rfl) (Classical.byContradiction q414) (Tropic.Step.cmp_z _ _ _ _ q14) q42 :); have q433 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q415 _ q432) :);
     have q434 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q37 _ q38) _ q433 :); have q435 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 27 rfl rfl) q14 q17 _ q434
     (@Tropic.checked q11 q35 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q435 q437) :)
   exact Classical.byContradiction q439)

end Plates

end OAI.NumberTheory.RankCircuits.Square
