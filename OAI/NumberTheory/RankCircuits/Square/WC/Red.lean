-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Base

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {d : W.Bundle R R'}

variable [W.Sound]

theorem mod_sub_dim (a : W.Bundle X X') (U : X.Sub) : t.r.Mod U.dim := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.R.val (Sub.dim U)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => Scale.R.val (dim X)) fun h => Tropic.Op.sub q4 q2 (Scale.R.val (dim X))) }) 3
     (Tropic.Op.sub q4 q2 (Scale.R.val (dim X))) 7 rfl rfl
   have q9 := Iff.mp (@RTrop.le G (Sub.dim U) (dim X)) (@Sub.dim_le G κC C X U)
   have q10 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q2 (Scale.R.val (dim X)))) (Tropic.Op.leSub q4 q2 (Scale.R.val (dim X))) q9
   have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => Scale.R.val (dim X)) fun h => Tropic.Op.sub q4 q2 (Scale.R.val (dim X))) }) 2 (Scale.R.val
     (dim X)) 7 rfl rfl
   have q15 := @Iff.mp _ (Tropic.Good q4 true false q2) (@RTrop.le G 0 (Sub.dim U)) (@Sub.dim_nonneg G κC C X U)
   have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => Scale.R.val (dim X)) fun h => Tropic.Op.sub q4 q2 (Scale.R.val (dim X))) }) 0 q5 7 rfl rfl
   have q25 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => Scale.R.val (dim X)) fun h => Tropic.Op.sub q4 q2 (Scale.R.val (dim X))) }) 1 q2 7 rfl rfl
   have q26 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => Scale.R.val (dim X)) fun h => Tropic.Op.sub q4 q2 (Scale.R.val (dim X))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q28 := fun (q1 : ¬Scale.Mod t.r q2) => have q6 := (Tropic.Step.cmp_link q4 (Scale.v G) q2 q5 (@Scale.R.mod G (Sub.dim U)) (Tropic.Step.cmp_z q4 (Scale.v t.r) q2 q5 q1) :); have q17 := (fun (q14 : Tropic.Good q4 true true q2) =>
     Tropic.Step.cmp_z q4 (Scale.v t.r) q2 q5 q1 (Tropic.Step.sign_zero _ _ q15 q14) :); have q19 := (fun (q7 : ¬Tropic.Promo q4 true q2 (Scale.R.val (dim X))) => have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q11 q7) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q8 q10) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q2 _
     (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q4 q2 _))) _ q12 :); (Tropic.Lin.finish q4
     ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => Scale.R.val (dim X)) fun h => Tropic.Op.sub q4 q2 (Scale.R.val (dim X))) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1))
     (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q13 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q19) :); have q21 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q20 (Tropic.Step.cmp_z q4 (Scale.v t.r) q2 q5 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q22
     (@mod_dim _ _ _ _ _ _ _ qi1 X X' a) q21 (Tropic.Mag.rootMark q4 (Scale.v t.r)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q4 _ _ _ q2 _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _ _ q11 q20 (Tropic.Step.cmp_z q4
     (Scale.v t.r) q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q25 q1 q6 _ q24 q26 :); (Tropic.Mag.finish _ _ q27 :)
   exact Classical.byContradiction q28)

theorem dim_hot (a : W.Bundle X X') (hp : p ∈ t.primes) :
    (X' p).dim = G.res t.bar * X.dim := by
  simpa [a.red_top hp] using a.dim_red hp ⊤

theorem red_bot (a : W.Bundle X X') (hp : p ∈ t.primes) : a.red p ⊥ = ⊥ :=
  Sub.dim_eq_zero.mp (by simp [a.dim_red hp])

theorem mod_dim_hot (a : W.Bundle X X') (hp : p ∈ t.primes) :
    t.r.Mod (X' p).dim := by rw [a.dim_hot hp]; (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1
                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                 let q5 := Tropic.Step.one q4
                                                 have q8 := fun (q6 : Tropic.Good q4 false false t.bar) => @Iff.mp (0 < t.bar) (¬Tropic.Good q4 true true t.bar) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) t.bar) (And.left
                                                   (@Roof.bar_bounds G t)) (Tropic.Step.of_zero q4 t.bar true q6)
                                                 let q9 := Scale.v t.r
                                                 have q10 := Tropic.Step.cmp_link q4 q9 t.bar q5 (And.right (@Roof.bar_bounds G t)) q8
                                                 let q11 := Scale.R.val (Scale.res G t.bar)
                                                 let q12 := q11 * Scale.R.val (dim X)
                                                 have q13 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q11) fun h => q5) (Tropic.fork q4 2 (fun h => q11)
                                                                                       (Tropic.fork q4 3 (fun h => Scale.R.val (dim X)) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4
                                                   (Scale.v t.h)) (Tropic.fork q4 7 (fun h => Scale.v G) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar))) }) 9 t.bar 13 rfl rfl
                                                 have q14 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q11) fun h => q5) (Tropic.fork q4 2 (fun h => q11)
                                                                                       (Tropic.fork q4 3 (fun h => Scale.R.val (dim X)) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4
                                                   (Scale.v t.h)) (Tropic.fork q4 7 (fun h => Scale.v G) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar))) }) 1 q5 13 rfl rfl
                                                 have q15 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v G) q9) (Scale.v t.h))
                                                 have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                 have q17 := Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q14 (And.right (@Roof.bar_bounds G t)) q8 q16
                                                 have q19 := @Iff.mp _ (¬Tropic.Cmp q4 q9 (Scale.v t.h) q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_h G t)))
                                                 have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q14)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ _ _
                                                   (@Tropic.spot_intro q4 _ 6 _ 13 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q15)) _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 13 rfl rfl) _ _
                                                   (@Tropic.spot_intro q4 _ 6 _ 13 rfl rfl) (@Tropic.Step.cost_lb q4 _) (@Tropic.Step.cmp_z q4 q9 _ q5 q19) (@Tropic.Mag.twoMark q4 _)))
                                                 have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q4 _ 5 _ 13 rfl rfl) q19 q10 _ q20 (@Tropic.checked q4 _ _ 13 rfl rfl)
                                                 have q22 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v t.h) (Scale.v G) q5) (Iff.refl (¬Grow (Scale.v t.h) (Scale.v G) 1)) (@And.left _ _ (@Roof.gaps_h G t))
                                                 let q23 := Tropic.Step.two q4
                                                 have q24 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q11) fun h => q5) (Tropic.fork q4 2 (fun h => q11)
                                                                                       (Tropic.fork q4 3 (fun h => Scale.R.val (dim X)) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4
                                                   (Scale.v t.h)) (Tropic.fork q4 7 (fun h => Scale.v G) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar))) }) 7 (Scale.v G) 13 rfl rfl
                                                 have q25 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q11) fun h => q5) (Tropic.fork q4 2 (fun h => q11)
                                                                                       (Tropic.fork q4 3 (fun h => Scale.R.val (dim X)) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4
                                                   (Scale.v t.h)) (Tropic.fork q4 7 (fun h => Scale.v G) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar))) }) 8 (Tropic.Step.cost q4 (Scale.v G)) 13 rfl rfl
                                                 have q26 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v G) q9) (Scale.v t.h))
                                                 have q27 := Tropic.Mag.weak _ _ _ q23 _ _ q24 _ _ q25 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q22) q26
                                                 have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 8 _ 13 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ q9 (Tropic.Mag.leftMark _ _ _ _ q15))) _ q27
                                                 have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q14)) _ q28
                                                 have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q4 _ 7 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Roof.gaps_h G t))) q10 _ q29
                                                   (@Tropic.checked q4 _ _ 13 rfl rfl)
                                                 have q32 := fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) t.bar q5) => have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 q5 13 rfl rfl) _ _
                                                   (@Tropic.spot_intro q4 _ 9 _ 13 rfl rfl) q2 q10 _ q17 (@Tropic.checked q4 _ _ 13 rfl rfl) :); have q31 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q21) q30 :);
                                                   (Tropic.Mag.finish _ _ q31 :)
                                                 have q33 := Tropic.Op.impApp _ _ (@Scale.res_approx G t.bar) (Classical.byContradiction q32)
                                                 have q34 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (t.bar - q11)) (@Iff.refl _) q33
                                                 have q36 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 13 rfl rfl) q11 _
                                                   (@Tropic.spot_intro q4 _ 2 q11 13 rfl rfl) _ _ q13 (@Tropic.Op.subRow q4 _ q11)))
                                                 have q51 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q11) fun h => q5) (Tropic.fork q4 2 (fun h => q11)
                                                                                       (Tropic.fork q4 3 (fun h => Scale.R.val (dim X)) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4
                                                   (Scale.v t.h)) (Tropic.fork q4 7 (fun h => Scale.v G) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar))) }) 0 (t.bar - q11) 13 rfl rfl
                                                 have q56 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v G) q9) (Scale.v t.h)) _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q14))
                                                 have q57 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q11) fun h => q5) (Tropic.fork q4 2 (fun h => q11)
                                                                                       (Tropic.fork q4 3 (fun h => Scale.R.val (dim X)) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4
                                                   (Scale.v t.h)) (Tropic.fork q4 7 (fun h => Scale.v G) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar))) }) 2 q11 13 rfl rfl
                                                 have q58 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q11) fun h => q5) (Tropic.fork q4 2 (fun h => q11)
                                                                                       (Tropic.fork q4 3 (fun h => Scale.R.val (dim X)) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4
                                                   (Scale.v t.h)) (Tropic.fork q4 7 (fun h => Scale.v G) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar))) }) 3 (Scale.R.val (dim X)) 13 rfl rfl
                                                 have q59 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q11) fun h => q5) (Tropic.fork q4 2 (fun h => q11)
                                                                                       (Tropic.fork q4 3 (fun h => Scale.R.val (dim X)) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4
                                                   (Scale.v t.h)) (Tropic.fork q4 7 (fun h => Scale.v G) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar))) }) 4 q12 13 rfl rfl
                                                 have q65 := fun (q1 : ¬Scale.Mod t.r (Scale.R.val (Scale.res G t.bar * dim X))) => have q38 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q9 _ (@Tropic.Mag.negUnit q4 _ _
                                                   (@Tropic.Mag.ofOne q4 _ _ q14))) _ (@Tropic.Mag.ofUnit q4 _ q9 _ (@Tropic.Mag.ofMul q4 _ q11 _ (@Tropic.spot_intro q4 _ 2 q11 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) q12 _
                                                   (@Tropic.spot_intro q4 _ 4 q12 13 rfl rfl) rfl (@Tropic.Step.cmp_z q4 q9 q12 q5 q1))) :); have q41 := (fun (q39 : Tropic.Good q4 false false (Scale.R.val (dim X))) =>
                                                   have q40 := (Tropic.Step.prod_right q4 q11 (Scale.R.val (dim X)) q12 rfl q39 :); (Tropic.Step.cmp_z q4 q9 q12 q5 q1 q40 :) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) _ _ q14 (@mod_dim _ _ _ _ _ _ _ qi1 X X' a) q41 (Tropic.Mag.rootMark q4 q9) :); have q45 := (fun (q43 : Tropic.Good q4 false false q11) =>
                                                   have q44 := (Tropic.Step.prod_left q4 q11 (Scale.R.val (dim X)) q12 rfl q43 :); (Tropic.Step.cmp_z q4 q9 q12 q5 q1 q44 :) :); have q50 := (fun (q37 : Tropic.Cmp q4 q23 q11 t.bar) =>
                                                   have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 q11 13 rfl rfl) _ _ q13 q37 q45 (Tropic.Mag.twoMark q4 q9) :); have q47 := (Tropic.Mag.plus _ _ _ _
                                                   (@Tropic.Mag.weak q4 _ q9 q9 _ _ q13 q5 _ q14 (And.right (@Roof.bar_bounds G t)) q8 (Tropic.Mag.rootMark q4 q9)) _ q46 :); have q48 := (Tropic.Mag.plus _ _ _ _ q38 _
                                                   (Tropic.Mag.plus _ _ _ _ q42 _ q47) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q4 _ 4 q12 13 rfl rfl) q1 q10 _ q48 (@Tropic.checked q4 _ _ 13 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q49 :) :); have q54 := (fun (q35 : ¬Tropic.Cmp q4 q23 q11 (t.bar - q11)) => have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))
                                                   (Tropic.Lin.ofSmall _ _ false _ true _ _ q13 q50) (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q51 q35) :); (Tropic.Lin.finish q4
                                                   ({ base := 13, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => t.bar - q11) fun h => q5) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => Scale.R.val
                                                        (dim X)) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q4 (Scale.v t.h)) (Tropic.fork q4 7 (fun h => Scale.v G) (Tropic.fork q4 8
                                                   (fun h => Tropic.Step.cost q4 (Scale.v G)) fun h => t.bar))) }) false q11 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q11 13 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))) (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q52) 0
                                                   (@Tropic.checked q4 _ _ 13 rfl rfl) q45 :) :); have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q45 :); have q60 := (Tropic.Mag.ofMul _ _ _ _ q57 _ _ q58 _ _ q59
                                                   (@Eq.refl (Hy ℝ) q12) (Tropic.Step.cmp_z q4 q9 q12 q5 q1) :); have q61 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v G) q9) (Scale.v t.h)) _ q60 :);
                                                   have q62 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q56 _ q61) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.strong q4 _ _ q9 q5 _ q14 q12 _ q59 q1 q10) _ (@Tropic.Mag.plus q4 _ _ _
                                                   (@Tropic.Mag.weak q4 _ _ q9 _ _ q58 q5 _ q14 (@mod_dim _ _ _ _ _ _ _ qi1 X X' a) q41 q16) _ (@Tropic.Mag.weak q4 _ _ q23 q11 _ q57 _ _ q51 (Classical.byContradiction q54) q45 q26))) :);
                                                   have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q34 q55 _ q62 (@Tropic.checked q4 _ _ 13 rfl rfl) :);
                                                   have q64 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q63 q21) q30 :); (Tropic.Mag.finish _ _ q64 :)
                                                 exact Classical.byContradiction q65)

theorem red_leak (a : W.Bundle X X') (hp : p ∈ t.primes) (U V : X.Sub) :
    (a.red p U).leak (a.red p V) ≤ G.res t.bar * U.leak V := by
  have h := Sub.dim_mono (le_inf (a.red_mono hp (inf_le_left (a:=U) (b:=V)))
    (a.red_mono hp inf_le_right))
  rw [a.dim_red hp] at h
  rw [Sub.leak, Sub.leak, a.dim_red hp]
  (set_option backward.isDefEq.respectTransparency false in
   have q5 := fun (q1 : ¬Scale.res G t.bar * Sub.dim U - Sub.dim (red a p U ⊓ red a p V) ≤ Scale.res G t.bar * (Sub.dim U - Sub.dim (U ⊓ V))) =>
     have q2 : ((Scale.res G t.bar * Sub.dim (U ⊓ V)) : (Scale.R G)) ≤ (Sub.dim (red a p U ⊓ red a p V)) := (h :);
     have q3 : ((Scale.res G t.bar * (Sub.dim U - Sub.dim (U ⊓ V))) : (Scale.R G)) < (Scale.res G t.bar * Sub.dim U - Sub.dim (red a p U ⊓ red a p V)) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination q2 + q3 : (0 : (Scale.R G)) < 0) :)
   exact Classical.byContradiction q5)

namespace Arrow

omit [W.Sound] in
theorem congr {f g f' g'} (hf : a.Arrow b f f')
    (h : f = g) (h' : ∀ p, f' p = g' p) : a.Arrow b g g' := by
  rwa [← h, ← funext h']

theorem sub {f g f' g'} (hf : a.Arrow b f f') (hg : a.Arrow b g g') :
    a.Arrow b (f-g) (fun p => f' p - g' p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pair {f g f' g'} (hf : a.Arrow b f f') (hg : a.Arrow c g g') :
    a.Arrow (b ×ᵥ c) (f.pair g) (fun p => (f' p).pair (g' p)) := by
  refine (((b.arrow_inl c).comp hf).add ((b.arrow_inr c).comp hg)).congr ?_ ?_
  · ext <;> simp
  · intro; ext <;> simp

theorem prod {f g f' g'} (hf : a.Arrow b f f') (hg : c.Arrow d g g') :
    (a ×ᵥ c).Arrow (b ×ᵥ d) (f.prod g) (fun p => (f' p).prod (g' p)) :=
  (hf.comp (arrow_fst a c)).pair (hg.comp (arrow_snd a c))

theorem copair {f g f' g'} (hf : a.Arrow c f f') (hg : b.Arrow c g g') :
    (a ×ᵥ b).Arrow c (f.copair g) (fun p => (f' p).copair (g' p)) :=
  (hf.comp (arrow_fst a b)).add (hg.comp (arrow_snd a b))

theorem red_maps {f f'} (hf : a.Arrow b f f') (hp : p ∈ t.primes)
    {U : X.Sub} {V : Y.Sub} (h : f.image U ≤ V) :
    (f' p).image (a.red p U) ≤ b.red p V :=
  (hf.red hp U).trans (b.red_mono hp h)

end Arrow

variable (a b)

theorem arrow_swap :
    (a ×ᵥ b).Arrow (b ×ᵥ a) (Hom.swap X Y) (fun _ => Hom.swap _ _) :=
  (a.arrow_snd b).pair (a.arrow_fst b)

theorem arrow_plus :
    (a ×ᵥ a).Arrow a (Hom.plus X) (fun _ => Hom.plus _) :=
  ((a.arrow_fst a).add (a.arrow_snd a)).congr (by ext; simp) (by intro; ext; simp)

theorem red_prod (hp : p ∈ t.primes) (U : X.Sub) (V : Y.Sub) :
    (a ×ᵥ b).red p (U.prod V) = (a.red p U).prod (b.red p V) := by
  apply Sub.eq_of_le_of_dim_ge
  · intro s x hx
    have h₁ : (Hom.fst ..).image (U.prod V) ≤ U := by
      simp [Hom.image_le_iff]; exact fun _ h _ => h
    have h₂ : (Hom.snd ..).image (U.prod V) ≤ V := by simp [Hom.image_le_iff]
    simpa using And.intro
      (Hom.map_mem ((a.arrow_fst b).red_maps hp h₁) hx)
      (Hom.map_mem ((a.arrow_snd b).red_maps hp h₂) hx)
  · simp [dim_red _ hp, Sub.dim_prod, mul_add]
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
