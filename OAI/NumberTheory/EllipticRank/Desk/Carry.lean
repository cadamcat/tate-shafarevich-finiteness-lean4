-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.NSA.RTrop

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

variable {G H : Scale}

/-- Agreement of a residue element above with one below. -/
def Carry (x : H.R) (a : G.R) : Prop := x.val =ₐ[G.v] a.val

namespace Carry

variable {x y : H.R} {a b : G.R}

lemma sub (p : Carry x a) (q : Carry y b) : Carry (x-y) (a-b) := by
  unfold Carry; rw [Scale.R.val_sub,Scale.R.val_sub]
  change _ - _ ≺ₐ[_] 1
  rw [sub_sub_sub_comm]
  exact Scale.Tiny.sub p q

lemma add (p : Carry x a) (q : Carry y b) : Carry (x+y) (a+b) := by
  unfold Carry; rw [Scale.R.val_add,Scale.R.val_add]
  change _ - _ ≺ₐ[_] 1
  rw [add_sub_add_comm]
  exact Scale.Tiny.add p q

lemma mul (p : Carry x a) (q : Carry y b) : Carry (x*y) (a*b) := by
  unfold Carry at *
  have : x.val*y.val =ₐ[G.v] a.val*y.val := by
    change _ - _ ≺ₐ[_] 1; rw [←sub_mul]; (set_option backward.isDefEq.respectTransparency false in
                                          let qq2 := Scale.R.val x - Scale.R.val a
                                          let qq3 := qq2 * Scale.R.val y
                                          have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                          have qq9 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) (Tropic.Step.one qq6) (Scale.R.val y - Scale.R.val b)) (@Iff.refl _) q
                                          have qq13 := Tropic.spot_intro qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq2) (Tropic.fork qq6 1 (fun h => Tropic.Step.one qq6) fun h => Scale.R.val y))
                                                                                  (Tropic.fork qq6 3 (fun h => qq3) (Tropic.fork qq6 4 (fun h => Scale.R.val y - Scale.R.val b) fun h => Scale.R.val b)) }) 1 (Tropic.Step.one qq6) 13 rfl rfl
                                          have qq14 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq13)
                                          let qq17 := Tropic.Step.two qq6
                                          have qq18 := Tropic.Op.subRow qq6 (Scale.R.val y) (Scale.R.val b)
                                          have qq19 := Tropic.spot_intro qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq2) (Tropic.fork qq6 1 (fun h => Tropic.Step.one qq6) fun h => Scale.R.val y))
                                                                                  (Tropic.fork qq6 3 (fun h => qq3) (Tropic.fork qq6 4 (fun h => Scale.R.val y - Scale.R.val b) fun h => Scale.R.val b)) }) 4
                                            (Scale.R.val y - Scale.R.val b) 13 rfl rfl
                                          have qq20 := Tropic.spot_intro qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq2) (Tropic.fork qq6 1 (fun h => Tropic.Step.one qq6) fun h => Scale.R.val y))
                                                                                  (Tropic.fork qq6 3 (fun h => qq3) (Tropic.fork qq6 4 (fun h => Scale.R.val y - Scale.R.val b) fun h => Scale.R.val b)) }) 5 (Scale.R.val b) 13 rfl rfl
                                          have qq21 := Tropic.spot_intro qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq2) (Tropic.fork qq6 1 (fun h => Tropic.Step.one qq6) fun h => Scale.R.val y))
                                                                                  (Tropic.fork qq6 3 (fun h => qq3) (Tropic.fork qq6 4 (fun h => Scale.R.val y - Scale.R.val b) fun h => Scale.R.val b)) }) 2 (Scale.R.val y) 13 rfl rfl
                                          have qq22 := Tropic.Lin.radd _ _ _ _ qq19 _ _ qq20 _ _ qq21 qq18
                                          have qq23 := Tropic.Lin.ofZero _ _ false (Scale.R.val y) _ (Tropic.Lin.rzNeg _ _ _ qq22)
                                          have qq43 := Tropic.spot_intro qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq2) (Tropic.fork qq6 1 (fun h => Tropic.Step.one qq6) fun h => Scale.R.val y))
                                                                                  (Tropic.fork qq6 3 (fun h => qq3) (Tropic.fork qq6 4 (fun h => Scale.R.val y - Scale.R.val b) fun h => Scale.R.val b)) }) 0 qq2 13 rfl rfl
                                          have qq44 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) (Tropic.Step.one qq6) qq2) (@Iff.refl _) p
                                          have qq45 := Tropic.checked qq6 ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq2) (Tropic.fork qq6 1 (fun h => Tropic.Step.one qq6) fun h => Scale.R.val y))
                                                                               (Tropic.fork qq6 3 (fun h => qq3) (Tropic.fork qq6 4 (fun h => Scale.R.val y - Scale.R.val b) fun h => Scale.R.val b)) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))))) 13 rfl rfl
                                          have qq47 := fun (qq1 : ¬Much (Scale.v G) qq3 1) => have qq8 := (fun (qq7 : ¬Tropic.Cmp qq6 (Scale.v G) (Tropic.Step.one qq6) qq3) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq7) :); have qq12 := (fun
                                            (qq4 : Tropic.Good qq6 false false qq2) => have qq10 := (Tropic.Step.prod_left qq6 qq2 (Scale.R.val y) qq3 rfl qq4 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq8)
                                            (Tropic.Step.cmp_z _ _ _ _ qq9) qq10 :) :); have qq15 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq14) _ (@Tropic.Mag.ofUnit qq6 _ _ _ (@Tropic.Mag.ofMul qq6 _ qq2 _
                                            (@Tropic.spot_intro qq6 _ 0 qq2 13 rfl rfl) _ _ (@Tropic.spot_intro qq6 _ 2 _ 13 rfl rfl) qq3 _ (@Tropic.spot_intro qq6 _ 3 qq3 13 rfl rfl) rfl (@Tropic.Step.cmp_link qq6 _ _ qq3
                                            (Classical.byContradiction qq8) (Tropic.Step.cmp_z _ _ _ _ qq9)))) :); have qq28 := (fun (qq25 : Tropic.Good qq6 false false (Scale.R.val y)) => have qq26 := (Tropic.Step.prod_right qq6 qq2
                                            (Scale.R.val y) qq3 rfl qq25 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq8) (Tropic.Step.cmp_z _ _ _ _ qq9) qq26 :) :); have qq33 := (fun (qq24 : Tropic.Cmp qq6 qq17
                                            (Scale.R.val y) (Scale.R.val b)) => have qq29 := (Tropic.Mag.weak _ _ _ _ _ _ qq20 _ _ qq13 (@Scale.R.mod G b) (Tropic.Step.cmp_link _ _ _ _ qq24 qq28) (Tropic.Mag.rootMark qq6 (Scale.v G)) :);
                                            have qq30 := (Tropic.Mag.plus _ _ _ _ qq29 _ (@Tropic.Mag.weak qq6 _ _ qq17 _ _ qq21 _ _ qq20 qq24 qq28 (@Tropic.Mag.twoMark qq6 _)) :); have qq31 := (Tropic.Mag.plus _ _ _ _
                                            (@Tropic.Mag.weak qq6 _ _ _ _ _ qq13 qq3 _ (@Tropic.spot_intro qq6 _ 3 qq3 13 rfl rfl) (Classical.byContradiction qq8) (Tropic.Step.cmp_z _ _ _ _ qq9) (@Tropic.Mag.rootMark qq6 _)) _ qq30 :);
                                            have qq32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq6 _ 0 qq2 13 rfl rfl) _ _ qq13 (@Iff.mp _ _ (@Iff.refl _) p) qq12 _ (Tropic.Mag.plus _ _ _ _ qq15 _ qq31)
                                            (@Tropic.checked qq6 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq32 :) :); have qq34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq20 qq33 :); have qq38 := (fun (qq16 : ¬Tropic.Cmp qq6 qq17
                                            (Scale.R.val y) (Scale.R.val y - Scale.R.val b)) => have qq35 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq19 qq16 :); have qq36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                            (Nat.pow 13 5)) qq34 (Tropic.Pack.spot (Nat.pow 13 4)) qq35 :); (Tropic.Lin.finish qq6
                                            ({ base := 13, env := Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => qq2) (Tropic.fork qq6 1 (fun h => Tropic.Step.one qq6) fun h => Scale.R.val y)) (Tropic.fork qq6 3 (fun h => qq3)
                                            (Tropic.fork qq6 4 (fun h => Scale.R.val y - Scale.R.val b) fun h => Scale.R.val b)) }) false (Scale.R.val y) false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro qq6 _ 2 _ 13 rfl rfl)
                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Lin.plus _ _ _ _ _ qq23 _ qq36) 0 (@Tropic.checked qq6 _ _ 13 rfl rfl) qq28 :) :);
                                            have qq39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq38) qq28 :); have qq40 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
                                            (@Tropic.spot_intro qq6 _ 4 _ 13 rfl rfl) _ _ qq13 qq9 qq39 :); have qq41 := (Tropic.Mag.plus _ _ _ _ qq40 _ (@Tropic.Mag.weak qq6 _ _ qq17 _ _ qq21 _ _ qq19 (Classical.byContradiction qq38) qq28
                                            (@Tropic.Mag.twoMark qq6 _)) :); have qq42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq6 _ _ _ _ _ qq13 qq3 _ (@Tropic.spot_intro qq6 _ 3 qq3 13 rfl rfl) (Classical.byContradiction qq8)
                                            (Tropic.Step.cmp_z _ _ _ _ qq9) (@Tropic.Mag.rootMark qq6 _)) _ qq41 :); have qq46 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq43 _ _ qq13 qq44 qq12 _ (Tropic.Mag.plus _ _ _ _ qq15 _ qq42) qq45 :);
                                            (Tropic.Mag.finish _ _ qq46 :)
                                          exact Classical.byContradiction qq47)
  have : a.val*y.val =ₐ[G.v] a.val*b.val := by
    change _ - _ ≺ₐ[_] 1; rw [←mul_sub]; (set_option backward.isDefEq.respectTransparency false in
                                          let qq2 := Scale.R.val y - Scale.R.val b
                                          let qq3 := Scale.R.val a * qq2
                                          have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                          have qq12 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2) fun h => Tropic.Step.one qq6) (Tropic.fork qq6 2 (fun h => Scale.R.val a) fun h =>
                                            qq3) }) 1 (Tropic.Step.one qq6) 11 rfl rfl
                                          have qq13 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq12)
                                          have qq15 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2) fun h => Tropic.Step.one qq6) (Tropic.fork qq6 2 (fun h => Scale.R.val a) fun h =>
                                            qq3) }) 2 (Scale.R.val a) 11 rfl rfl
                                          have qq16 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2) fun h => Tropic.Step.one qq6) (Tropic.fork qq6 2 (fun h => Scale.R.val a) fun h =>
                                            qq3) }) 0 qq2 11 rfl rfl
                                          have qq17 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2) fun h => Tropic.Step.one qq6) (Tropic.fork qq6 2 (fun h => Scale.R.val a) fun h =>
                                            qq3) }) 3 qq3 11 rfl rfl
                                          have qq19 := Tropic.Mag.ofUnit qq6 ({ base := 11, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2) fun h => Tropic.Step.one qq6) (Tropic.fork qq6 2 (fun h => Scale.R.val a) fun h =>
                                            qq3) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) qq13
                                          have qq28 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) (Tropic.Step.one qq6) qq2) (@Iff.refl _) q
                                          have qq29 := Tropic.checked qq6 ({ base := 11, env := Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq2) fun h => Tropic.Step.one qq6) (Tropic.fork qq6 2 (fun h => Scale.R.val a) fun h => qq3) })
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 11 2))))))) 11 rfl rfl
                                          have qq31 := fun (qq1 : ¬Much (Scale.v G) qq3 1) => have qq8 := (fun (qq7 : ¬Tropic.Cmp qq6 (Scale.v G) (Tropic.Step.one qq6) qq3) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq7) :); have qq11 := (fun
                                            (qq4 : Tropic.Good qq6 false false qq2) => have qq9 := (Tropic.Step.prod_right qq6 (Scale.R.val a) qq2 qq3 rfl qq4 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq8)
                                            (@Tropic.Step.cmp_z qq6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) this)) qq9 :) :); have qq14 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq8) (@Tropic.Step.cmp_z qq6 _ _ _ (@Iff.mp _ _
                                            (@Iff.refl _) this)) :); have qq18 := (Tropic.Mag.ofMul _ _ _ _ qq15 _ _ qq16 _ _ qq17 (@Eq.refl (Hy ℝ) qq3) qq14 :); have qq20 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq18 :);
                                            have qq21 := (Tropic.Mag.weak _ _ _ _ _ _ qq12 _ _ qq17 (Classical.byContradiction qq8) (@Tropic.Step.cmp_z qq6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) this)) (Tropic.Mag.rootMark qq6 (Scale.v G)) :);
                                            have qq25 := (fun (qq22 : Tropic.Good qq6 false false (Scale.R.val a)) => have qq23 := (Tropic.Step.prod_left qq6 (Scale.R.val a) qq2 qq3 rfl qq22 :); (Tropic.Step.cmp_link _ _ _ _
                                            (Classical.byContradiction qq8) (@Tropic.Step.cmp_z qq6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) this)) qq23 :) :); have qq26 := (Tropic.Mag.weak _ _ _ _ _ _ qq15 _ _ qq12 (@Scale.R.mod G a) qq25
                                            (Tropic.Mag.rootMark qq6 (Scale.v G)) :); have qq27 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq19 _ qq20) _ (Tropic.Mag.plus _ _ _ _ qq21 _ qq26) :);
                                            have qq30 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq16 _ _ qq12 qq28 qq11 _ qq27 qq29 :); (Tropic.Mag.finish _ _ qq30 :)
                                          exact Classical.byContradiction qq31)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1
   have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
   let qq5 := Tropic.Step.two qq4
   let qq6 := Scale.R.val (x * y) - Scale.R.val (a * b)
   have qq7 := Tropic.Op.subRow qq4 (Scale.R.val x * Scale.R.val y) (Scale.R.val a * Scale.R.val y)
   have qq8 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Scale.R.val a * Scale.R.val y - Scale.R.val a * Scale.R.val b) (Tropic.fork qq4 1 (fun h => Tropic.Step.one qq4) fun h => qq6))
                                          (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h => Scale.R.val a * Scale.R.val b) fun h => Scale.R.val x * Scale.R.val y) (Tropic.fork qq4 5 (fun h =>
     Scale.R.val x * Scale.R.val y - Scale.R.val a * Scale.R.val y) fun h => Scale.R.val a * Scale.R.val y)) }) 5 (Scale.R.val x * Scale.R.val y - Scale.R.val a * Scale.R.val y) 13 rfl rfl
   have qq9 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Scale.R.val a * Scale.R.val y - Scale.R.val a * Scale.R.val b) (Tropic.fork qq4 1 (fun h => Tropic.Step.one qq4) fun h => qq6))
                                          (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h => Scale.R.val a * Scale.R.val b) fun h => Scale.R.val x * Scale.R.val y) (Tropic.fork qq4 5 (fun h =>
     Scale.R.val x * Scale.R.val y - Scale.R.val a * Scale.R.val y) fun h => Scale.R.val a * Scale.R.val y)) }) 6 (Scale.R.val a * Scale.R.val y) 13 rfl rfl
   have qq10 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Scale.R.val a * Scale.R.val y - Scale.R.val a * Scale.R.val b) (Tropic.fork qq4 1 (fun h => Tropic.Step.one qq4) fun h => qq6))
                                           (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h => Scale.R.val a * Scale.R.val b) fun h => Scale.R.val x * Scale.R.val y) (Tropic.fork qq4 5 (fun h =>
     Scale.R.val x * Scale.R.val y - Scale.R.val a * Scale.R.val y) fun h => Scale.R.val a * Scale.R.val y)) }) 4 (Scale.R.val x * Scale.R.val y) 13 rfl rfl
   have qq11 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ qq8 _ _ qq9 _ _ qq10 qq7)
   have qq12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq4 _ _ _ (@Tropic.spot_intro qq4 _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 3 _ 13 rfl rfl) _ _ qq9 (@Tropic.Op.subRow qq4 _ _))
   have qq13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq4 _ qq6 _ (@Tropic.spot_intro qq4 _ 2 qq6 13 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 3 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 4 _ 13 rfl rfl) (@Tropic.Op.subRow qq4 _ _)) _
     (Tropic.Lin.rzPlus _ _ _ qq11 _ qq12)
   have qq18 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Scale.R.val a * Scale.R.val y - Scale.R.val a * Scale.R.val b) (Tropic.fork qq4 1 (fun h => Tropic.Step.one qq4) fun h => qq6))
                                           (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h => Scale.R.val a * Scale.R.val b) fun h => Scale.R.val x * Scale.R.val y) (Tropic.fork qq4 5 (fun h =>
     Scale.R.val x * Scale.R.val y - Scale.R.val a * Scale.R.val y) fun h => Scale.R.val a * Scale.R.val y)) }) 1 (Tropic.Step.one qq4) 13 rfl rfl
   have qq19 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Scale.R.val a * Scale.R.val y - Scale.R.val a * Scale.R.val b) (Tropic.fork qq4 1 (fun h => Tropic.Step.one qq4) fun h => qq6))
                                           (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h => Scale.R.val a * Scale.R.val b) fun h => Scale.R.val x * Scale.R.val y) (Tropic.fork qq4 5 (fun h =>
     Scale.R.val x * Scale.R.val y - Scale.R.val a * Scale.R.val y) fun h => Scale.R.val a * Scale.R.val y)) }) 2 qq6 13 rfl rfl
   have qq20 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) (Tropic.Step.one qq4) (Scale.R.val a * Scale.R.val y - Scale.R.val a * Scale.R.val b)) (@Iff.refl _) this
   have qq26 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Scale.R.val a * Scale.R.val y - Scale.R.val a * Scale.R.val b) (Tropic.fork qq4 1 (fun h => Tropic.Step.one qq4) fun h => qq6))
                                           (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h => Scale.R.val a * Scale.R.val b) fun h => Scale.R.val x * Scale.R.val y) (Tropic.fork qq4 5 (fun h =>
     Scale.R.val x * Scale.R.val y - Scale.R.val a * Scale.R.val y) fun h => Scale.R.val a * Scale.R.val y)) }) 0 (Scale.R.val a * Scale.R.val y - Scale.R.val a * Scale.R.val b) 13 rfl rfl
   have qq34 := Tropic.checked qq4 ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Scale.R.val a * Scale.R.val y - Scale.R.val a * Scale.R.val b) (Tropic.fork qq4 1 (fun h => Tropic.Step.one qq4) fun h => qq6))
                                        (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h => Scale.R.val a * Scale.R.val b) fun h => Scale.R.val x * Scale.R.val y) (Tropic.fork qq4 5 (fun h =>
     Scale.R.val x * Scale.R.val y - Scale.R.val a * Scale.R.val y) fun h => Scale.R.val a * Scale.R.val y)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 2)))))) 13 rfl rfl
   have qq36 := fun (qq1 : ¬AlmostEq (Scale.v G) (Scale.R.val (x * y)) (Scale.R.val (a * b))) => have qq16 := (fun (qq15 : ¬Tropic.Cmp qq4 (Scale.v G) (Tropic.Step.one qq4) qq6) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq15) :);
     have qq17 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq16) (@Tropic.Step.cmp_z qq4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) this)) :); have qq21 := (Tropic.Mag.weak _ _ _ _ _ _ qq18 _ _ qq19 (Classical.byContradiction qq16)
     (Tropic.Step.cmp_z _ _ _ _ qq20) (Tropic.Mag.rootMark qq4 (Scale.v G)) :); have qq24 := (fun (qq14 : Tropic.Cmp qq4 qq5 qq6 (Scale.R.val x * Scale.R.val y - Scale.R.val a * Scale.R.val y)) =>
     have qq22 := (Tropic.Mag.plus _ _ _ _ qq21 _ (@Tropic.Mag.weak qq4 _ _ qq5 qq6 _ qq19 _ _ qq8 qq14 qq17 (@Tropic.Mag.twoMark qq4 _)) :); have qq23 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq8 _ _ (@Tropic.spot_intro qq4 _ 1 _ 13 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) qqi1) (Tropic.Step.cmp_link _ _ _ _ qq14 qq17) _ qq22 (@Tropic.checked qq4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq23 :) :); have qq25 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq8 qq24 :);
     have qq31 := (fun (qq2 : ¬Tropic.Cmp qq4 qq5 qq6 (Scale.R.val a * Scale.R.val y - Scale.R.val a * Scale.R.val b)) => have qq27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq26 qq2 :); have qq28 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 13 5)) qq25 (Tropic.Pack.spot (Nat.pow 13 0)) qq27 :); have qq29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq6 _ qq13) _ qq28 :); (Tropic.Lin.finish qq4
     ({ base := 13, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Scale.R.val a * Scale.R.val y - Scale.R.val a * Scale.R.val b) (Tropic.fork qq4 1 (fun h => Tropic.Step.one qq4) fun h => qq6)) (Tropic.fork qq4 4 (Tropic.fork qq4 3
     (fun h => Scale.R.val a * Scale.R.val b) fun h => Scale.R.val x * Scale.R.val y) (Tropic.fork qq4 5 (fun h => Scale.R.val x * Scale.R.val y - Scale.R.val a * Scale.R.val y) fun h => Scale.R.val a * Scale.R.val y)) }) false qq6 false
     (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro qq4 _ 2 qq6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0)))) qq29 0 (@Tropic.checked qq4 _ _ 13 rfl rfl) qq17 :) :); have qq32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq31) qq17 :);
     have qq33 := (Tropic.Mag.plus _ _ _ _ qq21 _ (@Tropic.Mag.weak qq4 _ _ qq5 qq6 _ qq19 _ _ qq26 (Classical.byContradiction qq31) qq17 (@Tropic.Mag.twoMark qq4 _)) :);
     have qq35 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq26 _ _ qq18 qq20 qq32 _ qq33 qq34 :); (Tropic.Mag.finish _ _ qq35 :)
   exact Classical.byContradiction qq36)

lemma res (le : G ≤ H) {r : ℝˢ} (hr : G.Mod r) :
    Carry (H.res r) (G.res r) := by unfold Carry; (set_option backward.isDefEq.respectTransparency false in
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                   let q5 := Tropic.Step.two q4
                                                   let q6 := Scale.R.val (Scale.res H r) - Scale.R.val (Scale.res G r)
                                                   have q7 := Tropic.Op.subRow q4 r (Scale.R.val (Scale.res H r))
                                                   let q8 := Tropic.Step.one q4
                                                   let q9 := Tropic.Step.cost q4 (Scale.v G)
                                                   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q11 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => r - Scale.R.val (Scale.res G r)) fun h => q8) (Tropic.fork q4 2 (fun h =>
                                                                                      q6) (Tropic.fork q4 3 (fun h => Scale.R.val (Scale.res G r)) fun h => Scale.R.val (Scale.res H r)))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h =>
                                                     r - Scale.R.val (Scale.res H r)) (Tropic.fork q4 6 (fun h => r) fun h => q9)) (Tropic.fork q4 8 (fun h => Scale.v G) (Tropic.fork q4 9 (fun h => 2) fun h => Tropic.Op.sub q4 2
                                                     (Scale.v G)))) }
                                                   have q12 := Tropic.spot_intro q4 q11 5 (r - Scale.R.val (Scale.res H r)) 13 rfl rfl
                                                   have q13 := Tropic.spot_intro q4 q11 4 (Scale.R.val (Scale.res H r)) 13 rfl rfl
                                                   have q14 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ (Tropic.spot_intro q4 q11 6 r 13 rfl rfl) q7
                                                   have q15 := Tropic.spot_intro q4 q11 0 (r - Scale.R.val (Scale.res G r)) 13 rfl rfl
                                                   have q16 := Tropic.spot_intro q4 q11 3 (Scale.R.val (Scale.res G r)) 13 rfl rfl
                                                   have q17 := Tropic.Op.subRow q4 r (Scale.R.val (Scale.res G r))
                                                   have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ (Tropic.spot_intro q4 q11 6 r 13 rfl rfl) q17
                                                   have q19 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q18)
                                                   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) _ _
                                                     (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ q19
                                                   have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q8 (r - Scale.R.val (Scale.res G r))) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx G r) hr)
                                                   have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl)
                                                   have q25 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q24)
                                                   have q26 := Tropic.spot_intro q4 q11 8 (Scale.v G) 13 rfl rfl
                                                   have q30 := fun (q28 : Tropic.Good q4 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q28)
                                                   have q38 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 q11 _ (@Tropic.Lin.rscale q4 q11 _ _ (@Tropic.spot_intro q4 q11 9 _ 13 rfl rfl) q8 _
                                                     (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 10 _ 13 rfl rfl) _ _ q26 _ _
                                                     (@Tropic.spot_intro q4 q11 9 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                                   have q39 := Tropic.spot_intro q4 q11 10 (Tropic.Op.sub q4 2 (Scale.v G)) 13 rfl rfl
                                                   have q40 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v G))) (Tropic.Op.leSub q4 2 (Scale.v G)) (Scale.two_le G)
                                                   have q43 := fun (q37 : ¬Tropic.Promo q4 true q8 (Scale.v G)) => have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))
                                                     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q26 q37) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q39 q40) :);
                                                     (Tropic.Lin.finish q4 q11 true q8 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q41) 1 (@Tropic.checked q4 q11 _ 13 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                   have q44 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43)
                                                   have q45 := Tropic.Step.cmp_link _ q5 _ _ q44 (Tropic.Step.cmp_z _ _ _ _ q23)
                                                   have q46 := Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) le q45 (Tropic.Mag.rootMark q4 (Scale.v H))
                                                   have q51 := fun (q22 : ¬Tropic.Cmp q4 (Scale.v H) r q8) => have q35 := (fun (q27 : Tropic.Cmp q4 q5 q9 q8) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) q27 q30 (Tropic.Mag.twoMark q4 (Scale.v H)) :); have q32 := (Tropic.Mag.forceMark _ _ _ _ _
                                                     (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q25 _ q31) (@Tropic.checked q4 q11 _ 13 rfl rfl) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q11 6 r 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) hr (Tropic.Step.cmp_z _ _ _ _ q22) q32 :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                     (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 6 r 13 rfl rfl) q22 (Tropic.Step.cmp_z _ _ _ _ q23) _ q33 (@Tropic.checked q4 q11 _ 13 rfl rfl) :);
                                                     (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ _ q26 (Tropic.Step.cost_ub _ _ q35) q30 (Tropic.Mag.twoMark q4
                                                     (Scale.v H)) :); have q47 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q36 _ q46) :); have q48 := (Tropic.Mag.forceMark _ _ _ _ _
                                                     (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ q47 (@Tropic.checked q4 q11 _ 13 rfl rfl) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 6 r 13 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) hr (Tropic.Step.cmp_z _ _ _ _ q22) q48 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) _ _
                                                     (Tropic.spot_intro q4 q11 6 r 13 rfl rfl) q22 (Tropic.Step.cmp_z _ _ _ _ q23) _ q49 (@Tropic.checked q4 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :)
                                                   have q52 := Tropic.Op.impApp _ _ (@Scale.res_approx H r) (Classical.byContradiction q51)
                                                   have q53 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v H) q8 (r - Scale.R.val (Scale.res H r))) (@Iff.refl _) q52
                                                   have q74 := fun (q1 : ¬AlmostEq (Scale.v G) (Scale.R.val (Scale.res H r)) (Scale.R.val (Scale.res G r))) => have q55 := (fun (q54 : ¬Tropic.Cmp q4 (Scale.v G) q8 q6) => q1 (@Iff.mpr _ _
                                                     (@Iff.refl _) q54) :); have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q67 := (fun (q21 : Tropic.Cmp q4 q5 q6
                                                     (r - Scale.R.val (Scale.res H r))) => have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q6 13 rfl rfl) _ _ q12 q21 q56 (Tropic.Mag.twoMark q4 (Scale.v H)) :);
                                                     have q61 := (fun (q57 : Tropic.Cmp q4 q5 q9 q8) => have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q6 13 rfl rfl)
                                                     (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.forceMark q4 q11 _ _ _ (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ (@Tropic.Mag.plus q4 q11 _ _ q25 _
                                                     (@Tropic.Mag.weak q4 q11 _ q5 q9 _ (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) q8 _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) q57 q30 (Tropic.Mag.twoMark q4 (Scale.v H))))
                                                     (@Tropic.checked q4 q11 _ 13 rfl rfl)) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) q53 (Tropic.Step.cmp_link _ _ _ _ q21 q56) _
                                                     (Tropic.Mag.plus _ _ _ _ q58 _ q59) (@Tropic.checked q4 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q62 := (Tropic.Mag.weak _ _ _ q5 _ _
                                                     (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ _ q26 (Tropic.Step.cost_ub _ _ q61) q30 (Tropic.Mag.twoMark q4 (Scale.v H)) :); have q63 := (Tropic.Mag.plus _ _ _ _ q25 _
                                                     (Tropic.Mag.plus _ _ _ _ q62 _ q46) :); have q64 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q11 7 q9 13 rfl rfl) _ q63 (@Tropic.checked q4 q11 _ 13 rfl rfl) :);
                                                     have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q6 13 rfl rfl) (Classical.byContradiction q55)
                                                     (Tropic.Step.cmp_z _ _ _ _ q23) q64 :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) q53 (Tropic.Step.cmp_link _ _ _ _ q21 q56) _
                                                     (Tropic.Mag.plus _ _ _ _ q65 _ q59) (@Tropic.checked q4 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :); have q71 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (r - Scale.R.val
                                                     (Scale.res G r))) => have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q12 q67) (Tropic.Pack.spot
                                                     (Nat.pow 13 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q15 q2) :); have q69 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q20) _ q68 :);
                                                     (Tropic.Lin.finish q4 q11 false q6 false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q69 0 (@Tropic.checked q4 q11 _ 13 rfl rfl) q56 :) :); have q72 := (Tropic.Step.cmp_link _ _ _ _
                                                     (Classical.byContradiction q71) q56 :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (@Iff.mp _ _
                                                     (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G r) hr)) q72 _ (@Tropic.Mag.plus q4 q11 _ _ (@Tropic.Mag.weak q4 q11 _ _ q8 _ (Tropic.spot_intro q4 q11 1 q8 13 rfl rfl) q6 _
                                                     (Tropic.spot_intro q4 q11 2 q6 13 rfl rfl) (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 q11 _ q5 q6 _
                                                     (Tropic.spot_intro q4 q11 2 q6 13 rfl rfl) _ _ q15 (Classical.byContradiction q71) q56 (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 q11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q73 :)
                                                   exact Classical.byContradiction q74)

lemma one : Carry (1 : H.R) (1 : G.R) := by unfold Carry; (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                           let q4 := Tropic.Step.one q3
                                                           have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _
                                                             (@Scale.R.val H 1) (@Scale.R.val G 1)) (fun h => q4))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val H 1) (@Scale.R.val G 1)) 5 rfl rfl
                                                           have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _
                                                             (@Scale.R.val H 1) (@Scale.R.val G 1)) (fun h => q4))) 1 q4 5 rfl rfl
                                                           have q7 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 (Tropic.Op.subRow q3 q4 q4)
                                                           have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val H 1) (@Scale.R.val G 1)) _ (Tropic.Lin.rzNeg _ _ _ q7)
                                                           have q13 := fun (q11 : Tropic.Good q3 false false q4) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
                                                           have q16 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v G) (@Scale.R.val H 1) (@Scale.R.val G 1))) => have q10 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v G) q4
                                                             (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val H 1) (@Scale.R.val G 1)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :);
                                                             have q14 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q10) q13 :);
                                                             (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q14 :)
                                                           exact Classical.byContradiction q16)
lemma zero : Carry (0 : H.R) (0 : G.R) := by unfold Carry; (set_option backward.isDefEq.respectTransparency false in
                                                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                            have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
                                                            have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _
                                                              (@Scale.R.val H 0) (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q3))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val H 0)
                                                              (@Scale.R.val G 0)) 5 rfl rfl
                                                            have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _
                                                              (@Scale.R.val H 0) (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q3))) 1 (Tropic.Step.zero q3) 5 rfl rfl
                                                            have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                                                            have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) (@Scale.R.val G 0)) _ q7
                                                            let q10 := Tropic.Step.one q3
                                                            have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                                                            have q17 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v G) (@Scale.R.val H 0) (@Scale.R.val G 0))) => have q11 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v G) q10
                                                              (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) (@Scale.R.val G 0)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :);
                                                              have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11) q14 :);
                                                              (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                                                            exact Classical.byContradiction q17)
lemma ofNat (n : ℕ) [n.AtLeastTwo] :
    Carry (ofNat(n) : H.R) (ofNat(n) : G.R) := by unfold Carry; (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qi1
                                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                 have q4 := Tropic.Op.subRow q3 (OfNat.ofNat n) (OfNat.ofNat n)
                                                                 have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El
                                                                   (fixed ℝ)) _ (@Scale.R.val H (OfNat.ofNat n)) (@Scale.R.val G (OfNat.ofNat n))) (fun h => OfNat.ofNat n))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El
                                                                   (fixed ℝ)) _ (@Scale.R.val H (OfNat.ofNat n)) (@Scale.R.val G (OfNat.ofNat n))) 5 rfl rfl
                                                                 have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El
                                                                   (fixed ℝ)) _ (@Scale.R.val H (OfNat.ofNat n)) (@Scale.R.val G (OfNat.ofNat n))) (fun h => OfNat.ofNat n))) 1 (OfNat.ofNat n) 5 rfl rfl
                                                                 have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                                                                 have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val H (OfNat.ofNat n)) (@Scale.R.val G
                                                                   (OfNat.ofNat n))) _ q7
                                                                 let q10 := Tropic.Step.one q3
                                                                 have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                                                                 have q17 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v G) (@Scale.R.val H (OfNat.ofNat n)) (@Scale.R.val G (OfNat.ofNat n)))) => have q11 := (fun (q9 : @Not
                                                                   (@Tropic.Cmp q3 (Scale.v G) q10 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val H (OfNat.ofNat n)) (@Scale.R.val G
                                                                   (OfNat.ofNat n))))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11) q14 :);
                                                                   (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                                                                 exact Classical.byContradiction q17)

lemma tiny (p : Carry x a) (h : G.Tiny x.val) : a = 0 := by unfold Carry at *; (set_option backward.isDefEq.respectTransparency false in
                                                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                let q5 := Tropic.Step.two q4
                                                                                let q6 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val a) (@Scale.R.val G 0)
                                                                                have q7 := Tropic.Op.subRow q4 (Scale.R.val a) (Tropic.Step.zero q4)
                                                                                have q8 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val x) (Tropic.fork q4 1 (fun h =>
                                                                                                                     Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h =>
                                                                                  Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a)) }) 2 q6 11 rfl rfl
                                                                                have q9 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val x) (Tropic.fork q4 1 (fun h =>
                                                                                                                     Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h =>
                                                                                  Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a)) }) 3 (Tropic.Step.zero q4) 11 rfl rfl
                                                                                have q10 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val x) (Tropic.fork q4 1 (fun h =>
                                                                                                                      Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h =>
                                                                                  Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a)) }) 4 (Scale.R.val a) 11 rfl rfl
                                                                                have q11 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q7)
                                                                                have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl)
                                                                                  (@Tropic.Op.subRow q4 _ _))
                                                                                have q13 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
                                                                                have q14 := Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Lin.ofGood _ _ false q6 false _ _ q9 rfl)
                                                                                have q17 := Iff.refl (@Not (@Eq (Obj.El (fixed ℝ)) (Scale.R.val a) (@Scale.R.val G 0)))
                                                                                have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (Scale.R.val x)) (Iff.refl (¬Grow (Scale.v G) 1 (Scale.R.val x))) h
                                                                                have q25 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val x) (Tropic.fork q4 1 (fun h =>
                                                                                                                      Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h =>
                                                                                  Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a)) }) 5 (Scale.R.val x - Scale.R.val a) 11 rfl rfl
                                                                                have q26 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val x) (Tropic.fork q4 1 (fun h =>
                                                                                                                      Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h =>
                                                                                  Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a)) }) 1 (Tropic.Step.one q4) 11 rfl rfl
                                                                                have q27 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (Scale.R.val x - Scale.R.val a)) (@Iff.refl _) p
                                                                                have q29 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val x) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4)
                                                                                                                   fun h => q6)) (Tropic.fork q4 3 (fun h => Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => Scale.R.val a) fun h =>
                                                                                  Scale.R.val x - Scale.R.val a)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                                                                have q32 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val x) (Tropic.fork q4 1 (fun h =>
                                                                                                                      Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h =>
                                                                                  Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a)) }) 0 (Scale.R.val x) 11 rfl rfl
                                                                                have q38 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val x) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4)
                                                                                                                   fun h => q6)) (Tropic.fork q4 3 (fun h => Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => Scale.R.val a) fun h =>
                                                                                  Scale.R.val x - Scale.R.val a)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                                                                have q40 := fun (q1 : ¬a = 0) => have q19 := (fun (q18 : Tropic.Good q4 false false (Scale.R.val a)) => q1 (@Iff.mpr _ _ (@RTrop.eq G a _) q18) :);
                                                                                  have q20 := (@Iff.mpr _ (¬Tropic.Good q4 false false (Scale.R.val a)) q17 q19 :); have q22 := (fun (q16 : ¬Tropic.Cmp q4 (Scale.v G)
                                                                                  (Tropic.Step.one q4) q6) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q6) (Iff.refl (¬Scale.Tiny G q6)) (Tropic.Op.impApp _ _ (@Scale.R.gap G a 0) q20) (@Iff.mpr _ _
                                                                                  (@Iff.refl _) q16) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q31 := (fun
                                                                                  (q15 : Tropic.Cmp q4 q5 q6 (Scale.R.val x - Scale.R.val a)) => have q28 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q26 q6 _ q8
                                                                                  (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 q6 _ q8 _ _ q25 q15 q24
                                                                                  (@Tropic.Mag.twoMark q4 _)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q26 q27 (Tropic.Step.cmp_link _ _ _ _ q15 q24) _ q28 q29 :);
                                                                                  (Tropic.Mag.finish _ _ q30 :) :); have q35 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (Scale.R.val x)) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                  (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q32 q2) (Tropic.Pack.spot (Nat.pow 11 5))
                                                                                  (Tropic.Lin.ofSmall _ _ false _ false _ _ q25 q31) :); (Tropic.Lin.finish q4
                                                                                  ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val x) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6))
                                                                                       (Tropic.fork q4 3 (fun h => Tropic.Step.zero q4) (Tropic.fork q4 4 (fun h => Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a)) }) false q6 true
                                                                                  (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q4 _ 2 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q33) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) q24 :) :);
                                                                                  have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q24 :); have q37 := (Tropic.Mag.plus _ _ _ _
                                                                                  (@Tropic.Mag.weak q4 _ _ _ _ _ q26 q6 _ q8 (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.rootMark q4 _)) _
                                                                                  (@Tropic.Mag.weak q4 _ _ q5 q6 _ q8 _ _ q32 (Classical.byContradiction q35) q24 (@Tropic.Mag.twoMark q4 _)) :);
                                                                                  have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q26 q23 q36 _ q37 q38 :); (Tropic.Mag.finish _ _ q39 :)
                                                                                exact Classical.byContradiction q40)

lemma mono (p : Carry x a) (q : Carry y b) (h : x ≤ y) : a ≤ b := by
  unfold Carry at *; (set_option backward.isDefEq.respectTransparency false in
                      have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                      let qq5 := Tropic.Op.sub qq4 (Scale.R.val a) (Scale.R.val b)
                      have qq6 := Tropic.Op.subRow qq4 (Scale.R.val a) (Scale.R.val b)
                      have qq7 := Tropic.spot_intro qq4 ({ base := 17, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Scale.R.val y - Scale.R.val b) fun h => Tropic.Step.one qq4) (Tropic.fork qq4 2 (fun h => qq5)
                                                             fun h => Scale.R.val b)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a) (Tropic.fork qq4 6 (fun h => Scale.R.val x)
                        (Tropic.fork qq4 7 (fun h => Scale.R.val y) fun h => Tropic.Op.sub qq4 (Scale.R.val x) (Scale.R.val y)))) }) 2 qq5 17 rfl rfl
                      have qq8 := Tropic.spot_intro qq4 ({ base := 17, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Scale.R.val y - Scale.R.val b) fun h => Tropic.Step.one qq4) (Tropic.fork qq4 2 (fun h => qq5)
                                                             fun h => Scale.R.val b)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a) (Tropic.fork qq4 6 (fun h => Scale.R.val x)
                        (Tropic.fork qq4 7 (fun h => Scale.R.val y) fun h => Tropic.Op.sub qq4 (Scale.R.val x) (Scale.R.val y)))) }) 3 (Scale.R.val b) 17 rfl rfl
                      have qq9 := Tropic.spot_intro qq4 ({ base := 17, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Scale.R.val y - Scale.R.val b) fun h => Tropic.Step.one qq4) (Tropic.fork qq4 2 (fun h => qq5)
                                                             fun h => Scale.R.val b)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a) (Tropic.fork qq4 6 (fun h => Scale.R.val x)
                        (Tropic.fork qq4 7 (fun h => Scale.R.val y) fun h => Tropic.Op.sub qq4 (Scale.R.val x) (Scale.R.val y)))) }) 4 (Scale.R.val a) 17 rfl rfl
                      have qq10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ qq7 _ _ qq8 _ _ qq9 qq6)
                      have qq11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq4 _ _ _ (@Tropic.spot_intro qq4 _ 5 _ 17 rfl rfl) _ _ qq9 _ _ (@Tropic.spot_intro qq4 _ 6 _ 17 rfl rfl) (@Tropic.Op.subRow qq4 _ _))
                      have qq12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq10 _ qq11) _ (@Tropic.Lin.rzPlus qq4 _ _ (@Tropic.Lin.radd qq4 _ _ _ (@Tropic.spot_intro qq4 _ 0 _ 17 rfl rfl) _ _ qq8 _ _
                        (@Tropic.spot_intro qq4 _ 7 _ 17 rfl rfl) (@Tropic.Op.subRow qq4 _ _)) _ (@Tropic.Lin.radd qq4 _ _ _ (@Tropic.spot_intro qq4 _ 8 _ 17 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 7 _ 17 rfl rfl) _ _
                        (@Tropic.spot_intro qq4 _ 6 _ 17 rfl rfl) (@Tropic.Op.subRow qq4 _ _)))
                      have qq15 := Tropic.Op.leSub qq4 (Scale.R.val a) (Scale.R.val b)
                      let qq18 := Tropic.Step.two qq4
                      have qq21 := Iff.refl (¬Scale.Tiny G (Scale.R.val a - Scale.R.val b))
                      have qq29 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) (Tropic.Step.one qq4) (Scale.R.val y - Scale.R.val b)) (@Iff.refl _) q
                      have qq32 := Tropic.spot_intro qq4 ({ base := 17, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Scale.R.val y - Scale.R.val b) fun h => Tropic.Step.one qq4) (Tropic.fork qq4 2 (fun h => qq5)
                                                              fun h => Scale.R.val b)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a) (Tropic.fork qq4 6 (fun h => Scale.R.val x)
                        (Tropic.fork qq4 7 (fun h => Scale.R.val y) fun h => Tropic.Op.sub qq4 (Scale.R.val x) (Scale.R.val y)))) }) 5 (Scale.R.val x - Scale.R.val a) 17 rfl rfl
                      have qq33 := Tropic.spot_intro qq4 ({ base := 17, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Scale.R.val y - Scale.R.val b) fun h => Tropic.Step.one qq4) (Tropic.fork qq4 2 (fun h => qq5)
                                                              fun h => Scale.R.val b)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a) (Tropic.fork qq4 6 (fun h => Scale.R.val x)
                        (Tropic.fork qq4 7 (fun h => Scale.R.val y) fun h => Tropic.Op.sub qq4 (Scale.R.val x) (Scale.R.val y)))) }) 1 (Tropic.Step.one qq4) 17 rfl rfl
                      have qq34 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) (Tropic.Step.one qq4) (Scale.R.val x - Scale.R.val a)) (@Iff.refl _) p
                      have qq35 := Tropic.checked qq4 ({ base := 17, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Scale.R.val y - Scale.R.val b) fun h => Tropic.Step.one qq4) (Tropic.fork qq4 2 (fun h => qq5)
                                                           fun h => Scale.R.val b)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a) (Tropic.fork qq4 6 (fun h => Scale.R.val x)
                        (Tropic.fork qq4 7 (fun h => Scale.R.val y) fun h => Tropic.Op.sub qq4 (Scale.R.val x) (Scale.R.val y)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
                      have qq39 := Tropic.spot_intro qq4 ({ base := 17, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Scale.R.val y - Scale.R.val b) fun h => Tropic.Step.one qq4) (Tropic.fork qq4 2 (fun h => qq5)
                                                              fun h => Scale.R.val b)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a) (Tropic.fork qq4 6 (fun h => Scale.R.val x)
                        (Tropic.fork qq4 7 (fun h => Scale.R.val y) fun h => Tropic.Op.sub qq4 (Scale.R.val x) (Scale.R.val y)))) }) 8 (Tropic.Op.sub qq4 (Scale.R.val x) (Scale.R.val y)) 17 rfl rfl
                      have qq40 := Tropic.Op.leSub qq4 (Scale.R.val x) (Scale.R.val y)
                      have qq41 := @Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 (Scale.R.val x) (Scale.R.val y))) qq40 (Iff.mp (@RTrop.le H x y) h)
                      have qq42 := Tropic.spot_intro qq4 ({ base := 17, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Scale.R.val y - Scale.R.val b) fun h => Tropic.Step.one qq4) (Tropic.fork qq4 2 (fun h => qq5)
                                                              fun h => Scale.R.val b)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a) (Tropic.fork qq4 6 (fun h => Scale.R.val x)
                        (Tropic.fork qq4 7 (fun h => Scale.R.val y) fun h => Tropic.Op.sub qq4 (Scale.R.val x) (Scale.R.val y)))) }) 0 (Scale.R.val y - Scale.R.val b) 17 rfl rfl
                      have qq51 := Tropic.checked qq4 ({ base := 17, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Scale.R.val y - Scale.R.val b) fun h => Tropic.Step.one qq4) (Tropic.fork qq4 2 (fun h => qq5)
                                                           fun h => Scale.R.val b)) (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a) (Tropic.fork qq4 6 (fun h => Scale.R.val x)
                        (Tropic.fork qq4 7 (fun h => Scale.R.val y) fun h => Tropic.Op.sub qq4 (Scale.R.val x) (Scale.R.val y)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
                      have qq53 := fun (qq1 : ¬a ≤ b) => have qq17 := (fun (qq14 : Tropic.Good qq4 false false qq5) => have qq16 := (@Iff.mpr _ (Tropic.Good qq4 true true qq5) qq15 (Tropic.Step.of_zero _ _ true qq14) :); (qq1 (Iff.mpr
                        (@RTrop.le G a b) qq16) :) :); have qq25 := (fun (qq22 : Scale.R.val a = Scale.R.val b) => have qq23 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq4 _ _) qq22) :); have qq24 := (@Iff.mpr _
                        (Tropic.Good qq4 true true qq5) qq15 qq23 :); (qq1 (Iff.mpr (@RTrop.le G a b) qq24) :) :); have qq26 := (Iff.mpr (Iff.refl (¬Scale.R.val a = Scale.R.val b)) qq25 :); have qq28 := (fun (qq20 : ¬Tropic.Cmp qq4
                        (Scale.v G) (Tropic.Step.one qq4) qq5) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (Scale.R.val a - Scale.R.val b)) qq21 (Tropic.Op.impApp _ _ (@Scale.R.gap G a b) qq26) (@Iff.mpr _ _ (@Iff.refl _) qq20) :);
                        have qq30 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 1 _ 17 rfl rfl) _ _ qq7 (Classical.byContradiction qq28) (Tropic.Step.cmp_z _ _ _ _ qq29) (Tropic.Mag.rootMark qq4 (Scale.v G)) :);
                        have qq37 := (fun (qq13 : Tropic.Promo qq4 false qq5 (Scale.R.val x - Scale.R.val a)) => have qq19 := (Tropic.Step.cmp_link _ qq18 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq13) qq17 :);
                        have qq31 := (Tropic.Mag.plus _ _ _ _ qq30 _ (@Tropic.Mag.weak qq4 _ _ qq18 qq5 _ qq7 _ _ (@Tropic.spot_intro qq4 _ 5 _ 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq13) qq17 (@Tropic.Mag.twoMark qq4 _)) :);
                        have qq36 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq32 _ _ qq33 qq34 qq19 _ qq31 qq35 :); (Tropic.Mag.finish _ _ qq36 :) :); have qq38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq5 _ qq12)
                        (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq32 qq37) :); have qq46 := (fun (qq44 : Tropic.Good qq4 true true qq5) => have qq45 := (Iff.mpr (@RTrop.le G a b) (@Iff.mpr _ _ qq15 qq44) :);
                        (qq1 qq45 :) :); have qq48 := (fun (qq2 : ¬Tropic.Promo qq4 true qq5 (Scale.R.val y - Scale.R.val b)) => have qq43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))
                        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq42 qq2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Lin.ofGood _ _ _ qq5 _ _ _ qq39 qq41) :); (Tropic.Lin.finish qq4
                        ({ base := 17, env := Tropic.fork qq4 3 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Scale.R.val y - Scale.R.val b) fun h => Tropic.Step.one qq4) (Tropic.fork qq4 2 (fun h => qq5) fun h => Scale.R.val b))
                             (Tropic.fork qq4 5 (Tropic.fork qq4 4 (fun h => Scale.R.val a) fun h => Scale.R.val x - Scale.R.val a) (Tropic.fork qq4 6 (fun h => Scale.R.val x) (Tropic.fork qq4 7 (fun h => Scale.R.val y) fun h =>
                        Tropic.Op.sub qq4 (Scale.R.val x) (Scale.R.val y)))) }) true qq5 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro qq4 _ 2 qq5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.swap
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot
                        (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 17 8))))) (Tropic.Lin.plus _ _ _ _ _ qq38 _ qq43) 0 (@Tropic.checked qq4 _ _ 17 rfl rfl) qq46 :) :); have qq49 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq48) :);
                        have qq50 := (Tropic.Mag.plus _ _ _ _ qq30 _ (@Tropic.Mag.weak qq4 _ _ qq18 qq5 _ qq7 _ _ qq42 qq49 qq17 (@Tropic.Mag.twoMark qq4 _)) :); have qq52 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq42 _ _ qq33 qq29
                        (Tropic.Step.cmp_link _ qq18 _ _ qq49 qq17) _ qq50 qq51 :); (Tropic.Mag.finish _ _ qq52 :)
                      exact Classical.byContradiction qq53)

lemma transit {L : Scale} {c : L.R} (le : L ≤ G) (p : Carry x a) (q : Carry a c) :
    Carry x c := by unfold Carry at *; (set_option backward.isDefEq.respectTransparency false in
                                        have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                        let qq5 := Tropic.Step.two qq4
                                        let qq6 := Scale.R.val x - Scale.R.val c
                                        have qq7 := Tropic.Op.subRow qq4 (Scale.R.val x) (Scale.R.val a)
                                        let qq8 := Tropic.Step.one qq4
                                        let qq9 := Tropic.Step.cost qq4 (Scale.v L)
                                        have qq10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        let qq11 : (Tropic.Basis qq4) := { base := 13, env := Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => Scale.R.val a - Scale.R.val c) fun h => qq8) (Tropic.fork qq4 2 (fun h => qq6)
                                                                             (Tropic.fork qq4 3 (fun h => Scale.R.val c) fun h => Scale.R.val x))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Scale.R.val x - Scale.R.val a)
                                          (Tropic.fork qq4 6 (fun h => Scale.R.val a) fun h => qq9)) (Tropic.fork qq4 8 (fun h => Scale.v L) (Tropic.fork qq4 9 (fun h => 2) fun h => Tropic.Op.sub qq4 2 (Scale.v L)))) }
                                        have qq12 := Tropic.spot_intro qq4 qq11 5 (Scale.R.val x - Scale.R.val a) 13 rfl rfl
                                        have qq13 := Tropic.spot_intro qq4 qq11 6 (Scale.R.val a) 13 rfl rfl
                                        have qq14 := Tropic.spot_intro qq4 qq11 4 (Scale.R.val x) 13 rfl rfl
                                        have qq15 := Tropic.Lin.radd _ _ _ _ qq12 _ _ qq13 _ _ qq14 qq7
                                        have qq16 := Tropic.spot_intro qq4 qq11 0 (Scale.R.val a - Scale.R.val c) 13 rfl rfl
                                        have qq17 := Tropic.spot_intro qq4 qq11 3 (Scale.R.val c) 13 rfl rfl
                                        have qq18 := Tropic.Op.subRow qq4 (Scale.R.val a) (Scale.R.val c)
                                        have qq19 := Tropic.Lin.radd _ _ _ _ qq16 _ _ qq17 _ _ qq13 qq18
                                        have qq20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq15) _ (Tropic.Lin.rzNeg _ _ _ qq19)
                                        have qq21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq4 _ qq6 _ (@Tropic.spot_intro qq4 _ 2 qq6 13 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 3 _ 13 rfl rfl) _ _
                                          (@Tropic.spot_intro qq4 _ 4 _ 13 rfl rfl) (@Tropic.Op.subRow qq4 _ _)) _ qq20
                                        have qq25 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v L) qq8 (Scale.R.val a - Scale.R.val c)) (@Iff.refl _) q
                                        have qq27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq4 qq11 1 qq8 13 rfl rfl)
                                        have qq28 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq27)
                                        have qq29 := Tropic.spot_intro qq4 qq11 8 (Scale.v L) 13 rfl rfl
                                        have qq33 := fun (qq31 : Tropic.Good qq4 false false qq9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq31)
                                        have qq42 := Tropic.Lin.ofZero _ _ true qq8 _ (@Tropic.Lin.rzPlus qq4 qq11 _ (@Tropic.Lin.rscale qq4 qq11 _ _ (@Tropic.spot_intro qq4 qq11 9 _ 13 rfl rfl) qq8 _
                                          (Tropic.spot_intro qq4 qq11 1 qq8 13 rfl rfl) 1 2 (@Tropic.Op.castRow qq4 2)) _ (@Tropic.Lin.radd qq4 qq11 _ _ (@Tropic.spot_intro qq4 qq11 10 _ 13 rfl rfl) _ _ qq29 _ _
                                          (@Tropic.spot_intro qq4 qq11 9 _ 13 rfl rfl) (@Tropic.Op.subRow qq4 _ _)))
                                        have qq43 := Tropic.spot_intro qq4 qq11 10 (Tropic.Op.sub qq4 2 (Scale.v L)) 13 rfl rfl
                                        have qq44 := @Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 2 (Scale.v L))) (Tropic.Op.leSub qq4 2 (Scale.v L)) (Scale.two_le L)
                                        have qq47 := fun (qq41 : ¬Tropic.Promo qq4 true qq8 (Scale.v L)) => have qq45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))
                                          (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq29 qq41) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Lin.ofGood _ _ _ qq8 _ _ _ qq43 qq44) :);
                                          (Tropic.Lin.finish qq4 qq11 true qq8 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro qq4 qq11 1 qq8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                             (Tropic.Pack.spot (Nat.pow 13 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10))
                                             (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 13 10))))) (Tropic.Lin.plus _ _ _ _ _ qq42 _ qq45) 1 (@Tropic.checked qq4 qq11 _ 13 rfl rfl) (Tropic.Step.pos_one qq4) :)
                                        have qq48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq47)
                                        have qq49 := Tropic.Step.cmp_link _ qq5 _ _ qq48 (Tropic.Step.cmp_z _ _ _ _ qq25)
                                        have qq50 := Tropic.Mag.weak _ _ _ _ _ _ qq29 _ _ (Tropic.spot_intro qq4 qq11 1 qq8 13 rfl rfl) le qq49 (Tropic.Mag.rootMark qq4 (Scale.v G))
                                        have qq65 := Tropic.checked qq4 qq11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 13 2)))))) 13 rfl rfl
                                        have qq67 := fun (qq1 : ¬AlmostEq (Scale.v L) (Scale.R.val x) (Scale.R.val c)) => have qq24 := (fun (qq23 : ¬Tropic.Cmp qq4 (Scale.v L) qq8 qq6) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq23) :);
                                          have qq26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq24) (Tropic.Step.cmp_z _ _ _ _ qq25) :); have qq55 := (fun (qq22 : Tropic.Cmp qq4 qq5 qq6 (Scale.R.val x - Scale.R.val a)) =>
                                          have qq37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq11 2 qq6 13 rfl rfl) _ _ qq12 qq22 qq26 (Tropic.Mag.twoMark qq4 (Scale.v G)) :); have qq39 := (fun
                                          (qq30 : Tropic.Cmp qq4 qq5 qq9 qq8) => have qq34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq11 7 qq9 13 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 1 qq8 13 rfl rfl) qq30 qq33
                                          (Tropic.Mag.twoMark qq4 (Scale.v G)) :); have qq35 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq4 qq11 7 qq9 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq28 _ qq34)
                                          (@Tropic.checked qq4 qq11 _ 13 rfl rfl) :); have qq36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq11 1 qq8 13 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 2 qq6 13 rfl rfl)
                                          (Classical.byContradiction qq24) (Tropic.Step.cmp_z _ _ _ _ qq25) qq35 :); have qq38 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq12 _ _ (Tropic.spot_intro qq4 qq11 1 qq8 13 rfl rfl) (@Iff.mp _ _
                                          (@Iff.refl _) p) (Tropic.Step.cmp_link _ _ _ _ qq22 qq26) _ (Tropic.Mag.plus _ _ _ _ qq36 _ qq37) (@Tropic.checked qq4 qq11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq38 :) :);
                                          have qq40 := (Tropic.Mag.weak _ _ _ qq5 _ _ (Tropic.spot_intro qq4 qq11 7 qq9 13 rfl rfl) _ _ qq29 (Tropic.Step.cost_ub _ _ qq39) qq33 (Tropic.Mag.twoMark qq4 (Scale.v G)) :);
                                          have qq51 := (Tropic.Mag.plus _ _ _ _ qq28 _ (Tropic.Mag.plus _ _ _ _ qq40 _ qq50) :); have qq52 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq4 qq11 7 qq9 13 rfl rfl) _ qq51
                                          (@Tropic.checked qq4 qq11 _ 13 rfl rfl) :); have qq53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq11 1 qq8 13 rfl rfl) _ _ (Tropic.spot_intro qq4 qq11 2 qq6 13 rfl rfl)
                                          (Classical.byContradiction qq24) (Tropic.Step.cmp_z _ _ _ _ qq25) qq52 :); have qq54 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq12 _ _ (Tropic.spot_intro qq4 qq11 1 qq8 13 rfl rfl) (@Iff.mp _ _
                                          (@Iff.refl _) p) (Tropic.Step.cmp_link _ _ _ _ qq22 qq26) _ (Tropic.Mag.plus _ _ _ _ qq53 _ qq37) (@Tropic.checked qq4 qq11 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq54 :) :);
                                          have qq56 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq12 qq55 :); have qq61 := (fun (qq2 : ¬Tropic.Cmp qq4 qq5 qq6 (Scale.R.val a - Scale.R.val c)) =>
                                          have qq57 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq16 qq2 :); have qq58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 5)) qq56 (Tropic.Pack.spot (Nat.pow 13 0)) qq57 :);
                                          have qq59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq6 _ qq21) _ qq58 :); (Tropic.Lin.finish qq4 qq11 false qq6 false (Tropic.Pack.spot (Nat.pow 13 2))
                                          (@Tropic.spot_intro qq4 _ 2 qq6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6)))
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0)))) qq59 0 (@Tropic.checked qq4 qq11 _ 13 rfl rfl) qq26 :) :);
                                          have qq62 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq61) qq26 :); have qq63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq11 1 qq8 13 rfl rfl) _ _
                                          (Tropic.spot_intro qq4 qq11 2 qq6 13 rfl rfl) (Classical.byContradiction qq24) (Tropic.Step.cmp_z _ _ _ _ qq25) (Tropic.Mag.rootMark qq4 (Scale.v L)) :); have qq64 := (Tropic.Mag.weak _ _ _ _ _ _
                                          (Tropic.spot_intro qq4 qq11 2 qq6 13 rfl rfl) _ _ qq16 (Classical.byContradiction qq61) qq26 (Tropic.Mag.twoMark qq4 (Scale.v L)) :); have qq66 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq16 _ _
                                          (Tropic.spot_intro qq4 qq11 1 qq8 13 rfl rfl) qq25 qq62 _ (Tropic.Mag.plus _ _ _ _ qq63 _ qq64) qq65 :); (Tropic.Mag.finish _ _ qq66 :)
                                        exact Classical.byContradiction qq67)

lemma div (p : Carry x a) (q : Carry y b) (h : b ≠ 0) : Carry (x / y) (a / b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  apply p.mul
  unfold Carry at *
  rw [Scale.R.val_inv, Scale.R.val_inv]
  change _ - _ ≺ₐ[_] 1
  rw [inv_sub_inv (by (set_option backward.isDefEq.respectTransparency false in
                       have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                       let qq5 := Tropic.Step.two qq4
                       have qq6 := Tropic.Op.subRow qq4 (Scale.R.val y) (Scale.R.val b)
                       let qq7 := Tropic.Step.one qq4
                       let qq8 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val b) (@Scale.R.val G 0)
                       let qq9 : (Tropic.Basis qq4) := { base := 11, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => Scale.R.val y - Scale.R.val b) (Tropic.fork qq4 1 (fun h => qq7) fun h => qq8)) (Tropic.fork qq4 3 (fun h =>
                         Scale.R.val b) (Tropic.fork qq4 4 (fun h => Scale.R.val y) fun h => Tropic.Step.zero qq4)) }
                       have qq10 := Tropic.spot_intro qq4 qq9 0 (Scale.R.val y - Scale.R.val b) 11 rfl rfl
                       have qq11 := Tropic.spot_intro qq4 qq9 3 (Scale.R.val b) 11 rfl rfl
                       have qq12 := Tropic.spot_intro qq4 qq9 4 (Scale.R.val y) 11 rfl rfl
                       have qq13 := Tropic.Lin.radd _ _ _ _ qq10 _ _ qq11 _ _ qq12 qq6
                       have qq14 := Tropic.Lin.ofZero _ _ false (Scale.R.val b) _ (Tropic.Lin.rzNeg _ _ _ qq13)
                       have qq22 := fun (qq20 : Tropic.Good qq4 false false (Scale.R.val b)) => Iff.mp (Iff.refl (¬b = 0)) h (@Iff.mpr _ _ (@RTrop.eq G b _) qq20)
                       have qq27 := Tropic.Op.impApp _ _ (@Scale.R.gap G b 0) (@Iff.mpr _ _ (@Iff.refl _) qq22)
                       have qq29 := fun (qq26 : ¬Tropic.Cmp qq4 (Scale.v G) qq7 qq8) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 qq8) (Iff.refl (¬Scale.Tiny G qq8)) qq27 (@Iff.mpr _ _ (@Iff.refl _) qq26)
                       have qq30 := Tropic.Step.cmp_link qq4 (Scale.v G) (Scale.R.val b) qq7 (@Scale.R.mod G b) qq22
                       have qq31 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq9 1 qq7 11 rfl rfl) _ _ (Tropic.spot_intro qq4 qq9 2 qq8 11 rfl rfl) (Classical.byContradiction qq29) qq30 (Tropic.Mag.rootMark qq4 (Scale.v G))
                       have qq33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq13) _ (@Tropic.Lin.rzNeg qq4 qq9 _ (@Tropic.Lin.radd qq4 qq9 qq8 _ (Tropic.spot_intro qq4 qq9 2 qq8 11 rfl rfl) _ _
                         (@Tropic.spot_intro qq4 qq9 5 _ 11 rfl rfl) _ _ qq11 (@Tropic.Op.subRow qq4 _ _)))
                       have qq34 := Tropic.spot_intro qq4 qq9 5 (Tropic.Step.zero qq4) 11 rfl rfl
                       have qq35 := Tropic.Lin.ofGood _ _ false qq8 false _ _ qq34 rfl
                       have qq36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq8 _ qq33) (Tropic.Pack.spot (Nat.pow 11 5)) qq35
                       have qq40 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq29) qq30
                       have qq44 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) qq7 (Scale.R.val y - Scale.R.val b)) (@Iff.refl _) q
                       have qq45 := Tropic.checked qq4 qq9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                       have qq47 := fun (qq1 : ¬Scale.R.val y ≠ 0) => have qq16 := (fun (qq15 : ¬Tropic.Good qq4 false false (Scale.R.val y)) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq15) :); have qq17 := (Tropic.Lin.ofGood _ _ false
                         (Scale.R.val b) true _ _ qq12 (Classical.byContradiction qq16) :); have qq24 := (fun (qq2 : ¬Tropic.Cmp qq4 qq5 (Scale.R.val b) (Scale.R.val y - Scale.R.val b)) =>
                         have qq18 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq10 qq2 :); have qq19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) qq17 (Tropic.Pack.spot (Nat.pow 11 0)) qq18 :);
                         (Tropic.Lin.finish qq4 qq9 false (Scale.R.val b) true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro qq4 _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot
                         (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ qq14 _ qq19) 0 (@Tropic.checked qq4 qq9 _ 11 rfl rfl) qq22 :) :); have qq25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq24) qq22 :);
                         have qq37 := (Tropic.Lin.ofGood _ _ false qq8 true _ _ qq12 (Classical.byContradiction qq16) :); have qq42 := (fun (qq32 : ¬Tropic.Cmp qq4 qq5 qq8 (Scale.R.val y - Scale.R.val b)) =>
                         have qq38 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq10 qq32 :); have qq39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) qq37 (Tropic.Pack.spot (Nat.pow 11 0)) qq38 :);
                         (Tropic.Lin.finish qq4 qq9 false qq8 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro qq4 qq9 2 qq8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                         (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ qq36 _ qq39) 0 (@Tropic.checked qq4 qq9 _ 11 rfl rfl) qq40 :) :); have qq43 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro qq4 qq9 2 qq8 11 rfl rfl) _ _ qq10 (Classical.byContradiction qq42) qq40 (Tropic.Mag.twoMark qq4 (Scale.v G)) :); have qq46 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq10 _ _
                         (Tropic.spot_intro qq4 qq9 1 qq7 11 rfl rfl) qq44 qq25 _ (Tropic.Mag.plus _ _ _ _ qq31 _ qq43) qq45 :); (Tropic.Mag.finish _ _ qq46 :)
                       exact Classical.byContradiction qq47)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                   have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                                   have qq6 := fun (qq2 : Tropic.Good qq4 false false (Scale.R.val b)) => Iff.mp (Iff.refl (¬b = 0)) h (@Iff.mpr _ _ (@RTrop.eq G b _) qq2)
                                                                   have qq7 := @Iff.mpr _ (¬Tropic.Good qq4 false false (Scale.R.val b)) (Iff.refl (¬Scale.R.val b = 0)) qq6
                                                                   exact Classical.byContradiction (fun (qq1 : ¬Scale.R.val b ≠ 0) => qq1 qq7)))]
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := Scale.R.val b - Scale.R.val y
   let qq3 := qq2 / (Scale.R.val y * Scale.R.val b)
   let qq4 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val b) (@Scale.R.val G 0)
   have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
   have qq7 := Tropic.Op.subRow qq6 (Scale.R.val b) (Tropic.Step.zero qq6)
   let qq8 := Tropic.Step.one qq6
   let qq9 : (Tropic.Basis qq6) := { base := 27, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq4) fun h => Tropic.Step.zero qq6) (Tropic.fork qq6 2 (fun h => Scale.R.val b) (Tropic.fork qq6 3 (fun h =>
                                       Scale.R.val y - Scale.R.val b) fun h => qq8))) (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => Scale.R.val y) fun h => Scale.R.val y * Scale.R.val b) (Tropic.fork qq6 7 (fun h => Tropic.Op.inv qq6
     (Scale.R.val y * Scale.R.val b)) (Tropic.fork qq6 8 (fun h => qq2) fun h => qq3))) }
   have qq10 := Tropic.spot_intro qq6 qq9 1 (Tropic.Step.zero qq6) 27 rfl rfl
   have qq11 := Tropic.spot_intro qq6 qq9 2 (Scale.R.val b) 27 rfl rfl
   have qq12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq9 0 qq4 27 rfl rfl) _ _ qq10 _ _ qq11 qq7
   have qq13 := Tropic.Lin.ofZero _ _ false qq4 _ (Tropic.Lin.rzNeg _ _ _ qq12)
   have qq14 := Tropic.Lin.ofGood _ _ false qq4 false _ _ qq10 rfl
   let qq16 := Tropic.Step.two qq6
   have qq17 := Tropic.spot_intro qq6 qq9 3 (Scale.R.val y - Scale.R.val b) 27 rfl rfl
   have qq19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq9 _ (@Tropic.Lin.radd qq6 qq9 qq2 _ (Tropic.spot_intro qq6 qq9 8 qq2 27 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq9 5 _ 27 rfl rfl) _ _ qq11 (@Tropic.Op.subRow qq6 _ _))) _
     (@Tropic.Lin.rzNeg qq6 qq9 _ (@Tropic.Lin.radd qq6 qq9 _ _ qq17 _ _ qq11 _ _ (@Tropic.spot_intro qq6 qq9 5 _ 27 rfl rfl) (@Tropic.Op.subRow qq6 _ _)))
   have qq27 := fun (qq25 : Tropic.Good qq6 false false (Scale.R.val b)) => Iff.mp (Iff.refl (¬b = 0)) h (@Iff.mpr _ _ (@RTrop.eq G b _) qq25)
   have qq28 := Tropic.Step.cmp_link qq6 (Scale.v G) (Scale.R.val b) qq8 (@Scale.R.mod G b) qq27
   have qq29 := Tropic.Op.divRow qq6 qq2 (Scale.R.val y * Scale.R.val b)
   have qq37 := Tropic.Op.impApp _ _ (@Scale.R.gap G b 0) (@Iff.mpr _ _ (@Iff.refl _) qq27)
   have qq39 := fun (qq36 : ¬Tropic.Cmp qq6 (Scale.v G) qq8 qq4) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 qq4) (Iff.refl (¬Scale.Tiny G qq4)) qq37 (@Iff.mpr _ _ (@Iff.refl _) qq36)
   have qq40 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq9 4 qq8 27 rfl rfl) _ _ (Tropic.spot_intro qq6 qq9 0 qq4 27 rfl rfl) (Classical.byContradiction qq39) qq28 (Tropic.Mag.rootMark qq6 (Scale.v G))
   have qq41 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq39) qq28
   have qq44 := Tropic.Lin.ofZero _ _ false (Scale.R.val b) _ (@Tropic.Lin.rzNeg qq6 qq9 _ (@Tropic.Lin.radd qq6 qq9 _ _ qq17 _ _ qq11 _ _ (@Tropic.spot_intro qq6 qq9 5 _ 27 rfl rfl) (@Tropic.Op.subRow qq6 _ _)))
   have qq45 := Tropic.spot_intro qq6 qq9 5 (Scale.R.val y) 27 rfl rfl
   have qq47 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq6 qq9 4 qq8 27 rfl rfl)
   have qq48 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq47) 2
   have qq49 := Tropic.spot_intro qq6 qq9 6 (Scale.R.val y * Scale.R.val b) 27 rfl rfl
   have qq51 := Tropic.Step.inv_good qq6 (Scale.R.val y * Scale.R.val b) (Tropic.Op.inv qq6 (Scale.R.val y * Scale.R.val b)) rfl false false
   have qq57 := Tropic.spot_intro qq6 qq9 7 (Tropic.Op.inv qq6 (Scale.R.val y * Scale.R.val b)) 27 rfl rfl
   have qq76 := fun (qq1 : ¬Much (Scale.v G) qq3 1) => have qq24 := (fun (qq23 : ¬Tropic.Cmp qq6 (Scale.v G) qq8 qq3) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq23) :); have qq32 := (fun (qq22 : Tropic.Good qq6 false false qq2) =>
     have qq30 := (Tropic.Step.prod_left qq6 qq2 (Tropic.Op.inv qq6 (Scale.R.val y * Scale.R.val b)) qq3 qq29 qq22 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq24) qq28 qq30 :) :); have qq34 := (fun
     (qq18 : ¬Tropic.Cmp qq6 qq16 qq2 (Scale.R.val y - Scale.R.val b)) => have qq20 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq17 qq18 :); have qq21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq2 _ qq19)
     (Tropic.Pack.spot (Nat.pow 27 3)) qq20 :); (Tropic.Lin.finish qq6 qq9 false qq2 true (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro qq6 qq9 8 qq2 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
     (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))) (Tropic.Pack.spot (Nat.pow 27 3))) qq21 0 (@Tropic.checked qq6 qq9 _ 27 rfl rfl) qq32 :) :); have qq35 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq34) qq32 :); have qq54 := (fun (qq50 : Tropic.Good qq6 false false (Scale.R.val y * Scale.R.val b)) => have qq52 := (Tropic.Step.prod_right _ qq2 _ qq3 qq29 (Iff.mpr qq51 qq50) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq24) qq28 qq52 :) :); have qq55 := (Tropic.Mag.ofMul _ _ _ _ qq45 _ _ qq11 _ _ qq49 rfl qq54 :); have qq56 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _
     (Tropic.Mag.negUnit _ _ _ qq55) :); have qq58 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ qq49 _ _ qq57 rfl qq54) :); have qq59 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq58) _
     (@Tropic.Mag.ofUnit qq6 qq9 _ _ (@Tropic.Mag.ofMul qq6 qq9 qq2 _ (Tropic.spot_intro qq6 qq9 8 qq2 27 rfl rfl) _ _ qq57 qq3 _ (@Tropic.spot_intro qq6 qq9 9 qq3 27 rfl rfl) qq29 (@Tropic.Step.cmp_link qq6 _ qq8 qq3
     (Classical.byContradiction qq24) qq28))) :); have qq60 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq48 _ qq56) _ qq59 :); have qq72 := (fun (qq15 : Tropic.Cmp qq6 qq16 qq4 (Scale.R.val b)) =>
     have qq42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq9 0 qq4 27 rfl rfl) _ _ qq11 qq15 qq41 (Tropic.Mag.twoMark qq6 (Scale.v G)) :); have qq63 := (fun (qq46 : Tropic.Cmp qq6 qq16 (Scale.R.val b) (Scale.R.val y)) =>
     have qq61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq6 qq9 _ _ (@Tropic.Mag.weak qq6 qq9 _ _ qq8 _ (Tropic.spot_intro qq6 qq9 4 qq8 27 rfl rfl) qq3 _ (@Tropic.spot_intro qq6 qq9 9 qq3 27 rfl rfl)
     (Classical.byContradiction qq24) qq28 (Tropic.Mag.rootMark qq6 (Scale.v G))) _ (@Tropic.Mag.times qq6 qq9 _ _ qq40 2)) _ (@Tropic.Mag.plus qq6 qq9 _ _ (@Tropic.Mag.weak qq6 qq9 _ qq16 qq2 _
     (Tropic.spot_intro qq6 qq9 8 qq2 27 rfl rfl) _ _ qq17 (Classical.byContradiction qq34) qq32 (Tropic.Mag.twoMark qq6 (Scale.v G))) _ (@Tropic.Mag.plus qq6 qq9 _ _ (@Tropic.Mag.times qq6 qq9 _ _ qq42 2) _
     (@Tropic.Mag.weak qq6 qq9 _ qq16 _ _ qq11 _ _ qq45 qq46 qq27 (Tropic.Mag.twoMark qq6 (Scale.v G))))) :); have qq62 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq17 _ _ (Tropic.spot_intro qq6 qq9 4 qq8 27 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) q) qq35 _ (Tropic.Mag.plus _ _ _ _ qq60 _ qq61) (@Tropic.checked qq6 qq9 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ qq62 :) :); have qq64 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq45 qq63 :); have qq68 := (fun
     (qq43 : ¬Tropic.Cmp qq6 qq16 (Scale.R.val b) (Scale.R.val y - Scale.R.val b)) => have qq65 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq17 qq43 :); have qq66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 5))) qq64 (Tropic.Pack.spot (Nat.pow 27 3)) qq65 :); (Tropic.Lin.finish qq6 qq9 false (Scale.R.val b) true (Tropic.Pack.spot (Nat.pow 27 2)) qq11 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.spot (Nat.pow 27 3))))
     (Tropic.Lin.plus _ _ _ _ _ qq44 _ qq66) 0 (@Tropic.checked qq6 qq9 _ 27 rfl rfl) qq27 :) :); have qq69 := (Tropic.Mag.weak _ _ _ _ _ _ qq11 _ _ qq17 (Classical.byContradiction qq68) qq27 (Tropic.Mag.twoMark qq6 (Scale.v G)) :);
     have qq70 := (Tropic.Mag.plus _ _ _ _ qq40 _ (Tropic.Mag.plus _ _ _ _ qq42 _ qq69) :); have qq71 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq17 _ _ (Tropic.spot_intro qq6 qq9 4 qq8 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) q) qq35 _ qq70
     (@Tropic.checked qq6 qq9 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ qq71 :) :); have qq73 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq11 qq72 :); have qq74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 1)) qq14
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) qq73 :); (Tropic.Lin.finish qq6 qq9 false qq4 true (Tropic.Pack.spot (Nat.pow 27 0)) (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Lin.plus _ _ _ _ _ qq13 _ qq74) 0
                                                                      (@Tropic.checked qq6 qq9 _ 27 rfl rfl) qq41 :)
   exact Classical.byContradiction qq76)

end Carry
end OAI.NumberTheory.EllipticRank.Desk
