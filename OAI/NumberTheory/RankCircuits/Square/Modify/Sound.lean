-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Modify.Defs
public import OAI.NumberTheory.RankCircuits.Square.Budget

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096
open scoped HX.Sizes

namespace Curve
open Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [H.Rolls] {t : Roof G} {W : Curve C H t.double}
  {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj} {p : HPrime}

variable [W.Sound]

namespace Cover

omit [W.Sound] in
@[elab_as_elim] theorem ind
    {motive : W.modified.Bundle X X' → Prop}
    (label : ∀ a : Cover W X X', motive a.label)
    (a : W.modified.Bundle X X') : motive a := label a

variable (a : Cover W X X')

theorem gain_bot : a.gain ⊥ = 0 := by
  unfold gain
  rw [Scale.sumOn_congr t.pays (a.legal_gains ⊥)
    (g:=fun _ => 0) (by exact fun I => plot_fun fun J r x a => legal_auto 0 J) (fun p hp => by
      simp [gainAt, a.root.red_bot (t.only hp), Portal.cross])]
  simp

theorem mod_gain (U : X.Sub) : t.r.Mod (a.gain U) := by
  refine budget_sumOn t.pays ?_ (a.legal_gains U)
  intro p hp
  have h : t.r.Mod (a.hot p).dim := a.root.mod_dim_hot (t.only hp)
  have hu : t.r.Mod U.dim := a.root.mod_sub_dim U
  unfold gainAt
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := Sub.dim (Portal.cross (a.way p) (red a.root p U))
   let q3 := Scale.res G t.bar
   let q4 := 3 * q3 / 2
   let q5 := q4 * Sub.dim U
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   have q12 := fun (q10 : Tropic.Good q8 false false t.bar) => @Iff.mp (0 < t.bar) (¬Tropic.Good q8 true true t.bar) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) t.bar) (And.left (@Roof.bar_bounds G t)) (Tropic.Step.of_zero q8 t.bar true q10)
   let q13 := Scale.v t.r
   have q14 := Tropic.Step.cmp_link q8 q13 t.bar q9 (And.right (@Roof.bar_bounds G t)) q12
   let q15 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (3 * q3)) (@Scale.R.val G 2)
   let q16 := Scale.R.val q2
   let q17 := q16 - Scale.R.val q5
   let q18 := @Tropic.Basis.mk q8 (nat_lit 25) (@Tropic.fork q8 (nat_lit 7) (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => t.bar - Scale.R.val q3) fun h => q9) (Tropic.fork q8 2 (fun h => q15) fun h => Scale.R.val
     (Sub.dim U))) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => Scale.R.val q4 * Scale.R.val (Sub.dim U)) fun h => q17) (Tropic.fork q8 6 (fun h => Scale.v t.h) fun h => Tropic.Step.cost q8 (Scale.v t.h)))) (@Tropic.fork q8 (nat_lit 11)
     (@Tropic.fork q8 (nat_lit 9) (Tropic.fork q8 8 (fun h => Scale.v G) fun h => Tropic.Step.cost q8 (Scale.v G)) (@Tropic.fork q8 (nat_lit 10) (fun h => t.bar) (fun (x31 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 3) (Scale.R.val q3)))) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Scale.R.val q3) fun h => q16) (Tropic.fork q8 14 (fun h => Tropic.Op.sub q8 q16 (Scale.R.val (dim (a.hot p)))) fun h =>
     Scale.R.val (dim (a.hot p))))))
   have q19 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v G) q13) (Scale.v t.h))
   have q20 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
   have q21 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 10 t.bar 25 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q9 25 rfl rfl) (And.right (@Roof.bar_bounds G t)) q12 q20
   have q23 := Tropic.spot_intro q8 q18 6 (Scale.v t.h) 25 rfl rfl
   have q24 := @Iff.mp _ (¬Tropic.Cmp q8 q13 (Scale.v t.h) q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_h G t)))
   have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q18 _ _ (@Tropic.Mag.ofOne q8 q18 _ (Tropic.spot_intro q8 q18 1 q9 25 rfl rfl))) _ (@Tropic.Mag.plus q8 q18 _ _ (@Tropic.Mag.marked q8 q18 _ _ _
     (@Tropic.spot_intro q8 q18 7 _ 25 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _ q19)) _ (@Tropic.Mag.weak q8 q18 _ _ _ _ q23 _ _ (@Tropic.spot_intro q8 q18 7 _ 25 rfl rfl) (@Tropic.Step.cost_lb q8 _) (@Tropic.Step.cmp_z q8 q13 _ q9 q24)
     (@Tropic.Mag.twoMark q8 _)))
   have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 1 q9 25 rfl rfl) _ _ q23 q24 q14 _ q25 (@Tropic.checked q8 q18 _ 25 rfl rfl)
   have q27 := Tropic.spot_intro q8 q18 8 (Scale.v G) 25 rfl rfl
   have q28 := Tropic.spot_intro q8 q18 9 (Tropic.Step.cost q8 (Scale.v G)) 25 rfl rfl
   have q29 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v t.h) (Scale.v G) q9) (Iff.refl (¬Grow (Scale.v t.h) (Scale.v G) 1)) (@And.left _ _ (@Roof.gaps_h G t))
   let q30 := Tropic.Step.two q8
   have q31 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v G) q13) (Scale.v t.h))
   have q32 := Tropic.Mag.weak _ _ _ q30 _ _ q27 _ _ q28 (Tropic.Step.cost_lb q8 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q29) q31
   have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q18 _ _ _ (@Tropic.spot_intro q8 q18 9 _ 25 rfl rfl) (@Tropic.Mag.leftMark q8 _ _ q13 (Tropic.Mag.leftMark _ _ _ _ q19))) _ q32
   have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q18 _ _ (@Tropic.Mag.ofOne q8 q18 _ (Tropic.spot_intro q8 q18 1 q9 25 rfl rfl))) _ q33
   have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 1 q9 25 rfl rfl) _ _ q27 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Roof.gaps_h G t))) q14 _ q34 (@Tropic.checked q8 q18 _ 25 rfl rfl)
   have q37 := fun (q6 : ¬Tropic.Cmp q8 (Scale.v G) t.bar q9) => have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 1 q9 25 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 10 _ 25 rfl rfl) q6 q14 _ q21
     (@Tropic.checked q8 q18 _ 25 rfl rfl) :); have q36 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q26) q35 :); (Tropic.Mag.finish _ _ q36 :)
   have q38 := Tropic.Op.impApp _ _ (@Scale.res_approx G t.bar) (Classical.byContradiction q37)
   have q39 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 (t.bar - Scale.R.val q3)) (@Iff.refl _) q38
   have q41 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q8 q18 _ _ (@Tropic.spot_intro q8 q18 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 12 _ 25 rfl rfl) 1 3 (@Tropic.Op.scaleMul q8 _ _ _ 1 3 rfl (@Tropic.Op.castRow q8 3)))
   have q42 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q18 2 q15 25 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 11 _ 25 rfl rfl) _ _ (@Tropic.Op.scaleMul q8 _ _ q15 2 1 (@Tropic.Op.flipMul q8 _ _ q15 (@Tropic.Op.divRow q8 _ _))
     (@Tropic.Op.scaleInv q8 _ 0 1 (@Tropic.Op.castRow q8 2)))
   have q43 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 12 _ 25 rfl rfl) _ _ (Tropic.spot_intro q8 q18 10 t.bar 25 rfl rfl)
     (@Tropic.Op.subRow q8 _ _))) 3
   have q44 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q42) _ q43
   have q45 := Tropic.Lin.ofZero _ _ false q15 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q44)
   have q47 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q18 1 q9 25 rfl rfl)
   have q48 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q47)
   have q49 := Tropic.spot_intro q8 q18 3 (Scale.R.val (Sub.dim U)) 25 rfl rfl
   have q51 := Tropic.Lin.ofZero _ _ false q17 _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q17 _ (Tropic.spot_intro q8 q18 5 q17 25 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 4 _ 25 rfl rfl) q16 _
     (@Tropic.spot_intro q8 q18 13 q16 25 rfl rfl) (@Tropic.Op.subRow q8 q16 _)))
   have q53 := Tropic.spot_intro q8 q18 15 (Scale.R.val (dim (a.hot p))) 25 rfl rfl
   have q55 := Tropic.spot_intro q8 q18 14 (Tropic.Op.sub q8 q16 (Scale.R.val (dim (a.hot p)))) 25 rfl rfl
   have q56 := Tropic.Op.leSub q8 q16 (Scale.R.val (dim (a.hot p)))
   have q57 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q16 (Scale.R.val (dim (a.hot p))))) q56 (@Iff.mp _ _ (@RTrop.le G q2 _) (@Sub.dim_le G κH H _ _))
   have q61 := @Iff.mp _ (Tropic.Good q8 true false q16) (@RTrop.le G 0 q2) (@Sub.dim_nonneg G κH H _ _)
   have q85 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 10 t.bar 25 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q9 25 rfl rfl) (And.right (@Roof.bar_bounds G t)) q12 (Tropic.Mag.rootMark q8 q13)
   have q96 := Tropic.spot_intro q8 q18 0 (t.bar - Scale.R.val q3) 25 rfl rfl
   have q106 := fun (q1 : ¬Scale.Mod t.r (Scale.R.val (q2 - q5))) => have q71 := (fun (q52 : Tropic.Cmp q8 q30 q17 q16) => have q63 := (fun (q60 : Tropic.Good q8 true true q16) => Tropic.Step.cmp_link _ _ _ _ q52
     (Tropic.Step.cmp_z q8 q13 q17 q9 q1) (Tropic.Step.sign_zero _ _ q61 q60) :); have q65 := (fun (q54 : ¬Tropic.Cmp q8 q30 q16 (Scale.R.val (dim (a.hot p)))) => have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 15))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q53 q54) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q55 q57) :); have q59 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q8 q18 _ q16 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 14 _ 25 rfl rfl) _ _ q53 q16 _ (Tropic.spot_intro q8 q18 13 q16 25 rfl rfl) (@Tropic.Op.subRow q8 q16 _))) _ q58 :);
     (Tropic.Lin.finish q8 q18 true q16 true (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.spot_intro q8 q18 13 q16 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot
     (Nat.pow 25 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))))) q59 0
     (@Tropic.checked q8 q18 _ 25 rfl rfl) q63 :) :); have q66 := (Tropic.Step.cmp_link _ _ _ _ q52 (Tropic.Step.cmp_z q8 q13 q17 q9 q1) :); have q67 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q66 :);
     have q68 := (Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ (Tropic.spot_intro q8 q18 1 q9 25 rfl rfl) h q67 (Tropic.Mag.rootMark q8 q13) :); have q69 := (Tropic.Mag.plus _ _ _ _ q68 _ (@Tropic.Mag.plus q8 q18 q13 _
     (@Tropic.Mag.weak q8 q18 q13 q30 q17 _ (Tropic.spot_intro q8 q18 5 q17 25 rfl rfl) q16 _ (Tropic.spot_intro q8 q18 13 q16 25 rfl rfl) q52 (Tropic.Step.cmp_z q8 q13 q17 q9 q1) (@Tropic.Mag.twoMark q8 q13)) _
     (@Tropic.Mag.weak q8 q18 q13 q30 q16 _ (Tropic.spot_intro q8 q18 13 q16 25 rfl rfl) _ _ q53 (Classical.byContradiction q65) q66 (@Tropic.Mag.twoMark q8 q13))) :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q18 1 q9 25 rfl rfl) _ _ (Tropic.spot_intro q8 q18 5 q17 25 rfl rfl) q1 q14 _ q69 (@Tropic.checked q8 q18 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q70 :) :); have q72 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q8 q18 13 q16 25 rfl rfl) q71 :); have q76 := (fun (q50 : ¬Tropic.Cmp q8 q30 q17 (Scale.R.val q4 * Scale.R.val (Sub.dim U))) => have q73 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (@Tropic.spot_intro q8 q18 4 _ 25 rfl rfl) q50 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) q72 (Tropic.Pack.spot (Nat.pow 25 4)) q73 :); (Tropic.Lin.finish q8 q18 false q17 true
     (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.spot_intro q8 q18 5 q17 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q74) 0
     (@Tropic.checked q8 q18 _ 25 rfl rfl) (Tropic.Step.cmp_z q8 q13 q17 q9 q1) :) :); have q77 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q76) (Tropic.Step.cmp_z q8 q13 q17 q9 q1) :); have q78 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q8 q18 2 q15 25 rfl rfl) _ _ q49 _ _ (@Tropic.spot_intro q8 q18 4 _ 25 rfl rfl) rfl q77 :); have q81 := (fun (q79 : Tropic.Good q8 false false (Scale.R.val (Sub.dim U))) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q76) (Tropic.Step.cmp_z q8 q13 q17 q9 q1) (@Tropic.Step.prod_right q8 q15 _ _ rfl q79) :); have q82 := (Tropic.Mag.weak _ _ _ _ _ _ q49 _ _ (Tropic.spot_intro q8 q18 1 q9 25 rfl rfl) hu q81
     (Tropic.Mag.rootMark q8 q13) :); have q83 := (Tropic.Mag.ofUnit _ _ q13 _ q78 :); have q84 := (Tropic.Mag.plus _ _ _ _ q48 _ (Tropic.Mag.plus _ _ _ _ q83 _ q82) :); have q88 := (fun (q86 : Tropic.Good q8 false false q15) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q76) (Tropic.Step.cmp_z q8 q13 q17 q9 q1) (@Tropic.Step.prod_left q8 q15 _ _ rfl q86) :); have q93 := (fun (q46 : Tropic.Cmp q8 q30 q15 t.bar) =>
     have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 2 q15 25 rfl rfl) _ _ (Tropic.spot_intro q8 q18 10 t.bar 25 rfl rfl) q46 q88 (Tropic.Mag.twoMark q8 q13) :); have q90 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q8 q18 q13 q30 q17 _ (Tropic.spot_intro q8 q18 5 q17 25 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 4 _ 25 rfl rfl) (Classical.byContradiction q76) (Tropic.Step.cmp_z q8 q13 q17 q9 q1)
     (@Tropic.Mag.twoMark q8 q13)) _ q89 :); have q91 := (Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.plus _ _ _ _ q85 _ q90) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 1 q9 25 rfl rfl) _ _
     (Tropic.spot_intro q8 q18 5 q17 25 rfl rfl) q1 q14 _ q91 (@Tropic.checked q8 q18 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q92 :) :); have q94 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q8 q18 10 t.bar 25 rfl rfl) q93 :); have q95 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q94 3 :); have q100 := (fun (q40 : ¬Tropic.Cmp q8 q30 q15 (t.bar - Scale.R.val q3)) =>
     have q97 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q96 q40) 3 :); have q98 := (Tropic.Lin.plus _ _ _ _ _ q45 _ (Tropic.Lin.plus _ _ _ _ _ q95 _ q97) :);
     (Tropic.Lin.finish q8 q18 false q15 true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q8 q18 2 q15 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 25 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 12)) 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 2)) 2) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 11)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 10))))) 3))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) 3) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 0)) 3))) q98 1
     (@Tropic.checked q8 q18 _ 25 rfl rfl) q88 :) :); have q101 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q100) q88 :); have q102 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q18 _ q13 _ _ q49 q9 _
     (Tropic.spot_intro q8 q18 1 q9 25 rfl rfl) hu q81 q20) _ (@Tropic.Mag.plus q8 q18 _ _ (@Tropic.Mag.weak q8 q18 _ q30 q17 _ (Tropic.spot_intro q8 q18 5 q17 25 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 4 _ 25 rfl rfl)
     (Classical.byContradiction q76) (Tropic.Step.cmp_z q8 q13 q17 q9 q1) q31) _ (@Tropic.Mag.weak q8 q18 _ q30 q15 _ (Tropic.spot_intro q8 q18 2 q15 25 rfl rfl) _ _ q96 (Classical.byContradiction q100) q88 q31)) :);
     have q103 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q18 _ _ (@Tropic.Mag.ofUnit q8 q18 _ _ (Tropic.Mag.negUnit _ _ _ q47)) _ (@Tropic.Mag.plus q8 q18 _ _ (@Tropic.Mag.ofUnit q8 q18 _ _ q78) _
     (@Tropic.Mag.strong q8 q18 _ q13 q9 _ (Tropic.spot_intro q8 q18 1 q9 25 rfl rfl) q17 _ (Tropic.spot_intro q8 q18 5 q17 25 rfl rfl) q1 q14))) _ q102 :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) q39 q101 _ q103 (@Tropic.checked q8 q18 _ 25 rfl rfl) :); have q105 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q104 q26) q35 :);
     (Tropic.Mag.finish _ _ q105 :)
   exact Classical.byContradiction q106)

variable [W.IsFree]

omit [W.Sound] in
theorem free_red_doubled (hp : p ∈ t.primes) (U : X.Sub) :
    (a.root.red p U).Free (2 * G.res t.bar) U.dim := by
  rw [← t.res_double]
  exact a.root.free_red hp U

theorem free_doubled (hp : p ∈ t.primes) :
    (a.hot p).Free (2 * G.res t.bar) X.dim := by
  rw [← t.res_double]
  exact a.root.free hp

end Cover

variable [W.IsFree]

instance : W.modified.IsFree where
  free_red a p hp U := by
    exact (a.valid hp).free_send (a.free_doubled hp) (a.free_red_doubled hp U)

instance : W.modified.Sound where
  mod_dim a := by
    exact a.root.mod_dim
  mark_bot a := by
    induction a using Cover.ind with | label a =>
    simp [Cover.mark_label,a.gain_bot]
  mark_top a := by
    induction a using Cover.ind with | label a =>
    rw [a.mark_label]
    have : t.r.Mod (a.root.mark ⊤) := a.root.mark_top
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ qi3 qi4
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.two q4
     let q6 := Scale.R.val (mark a.root ⊤) + Scale.R.val (Cover.gain a ⊤)
     have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q6) (Tropic.fork q4 2 (fun h => Scale.R.val (Cover.gain a ⊤)) fun h => Scale.R.val (mark a.root ⊤)) }) 3
       (Scale.R.val (mark a.root ⊤)) 7 rfl rfl
     have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q6) (Tropic.fork q4 2 (fun h => Scale.R.val (Cover.gain a ⊤)) fun h => Scale.R.val (mark a.root ⊤)) }) 2
       (Scale.R.val (Cover.gain a ⊤)) 7 rfl rfl
     have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q6) (Tropic.fork q4 2 (fun h => Scale.R.val (Cover.gain a ⊤)) fun h => Scale.R.val
       (mark a.root ⊤)) }) 1 q6 7 rfl rfl
     have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (@Eq.refl (Hy ℝ) q6)
     have q11 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q10)
     have q21 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q6) (Tropic.fork q4 2 (fun h => Scale.R.val (Cover.gain a ⊤)) fun h => Scale.R.val (mark a.root ⊤)) }) 0
       (Tropic.Step.one q4) 7 rfl rfl
     have q24 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q6) (Tropic.fork q4 2 (fun h => Scale.R.val (Cover.gain a ⊤)) fun h => Scale.R.val (mark a.root ⊤)) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have q26 := fun (q1 : ¬Scale.Mod t.r (Scale.R.val (mark a.root ⊤ + Cover.gain a ⊤))) => have q13 := (Tropic.Step.cmp_z q4 (Scale.v t.r) q6 (Tropic.Step.one q4) q1 :); have q14 := (Tropic.Step.cmp_link q4 (Scale.v G) q6
       (Tropic.Step.one q4) (@Scale.R.mod G (mark a.root ⊤ + Cover.gain a ⊤)) q13 :); have q16 := (fun (q12 : Tropic.Cmp q4 q5 q6 (Scale.R.val (mark a.root ⊤))) => have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) _ _ q9 q1 q14 _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q7 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) this (@Tropic.Step.cmp_link q4 q5 q6 _ q12 q13)
       (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q5 q6 _ q9 _ _ q7 q12 q13 (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q15 :) :); have q19 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6
       (Scale.R.val (Cover.gain a ⊤))) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q7 q16) (Tropic.Pack.spot (Nat.pow 7 2))
       (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q2) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 q6 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q11 _ q17) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q13 :) :);
       have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q13 :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q21 (@Cover.mod_gain _ _ _ _ _ _ _ _ qi3 qi4 qi2 a ⊤) q20 (Tropic.Mag.rootMark q4 (Scale.v t.r)) :);
       have q23 := (Tropic.Mag.plus _ _ _ _ q22 _ (@Tropic.Mag.weak q4 _ _ q5 q6 _ q9 _ _ q8 (Classical.byContradiction q19) q13 (@Tropic.Mag.twoMark q4 _)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q9 q1 q14 _ q23 q24 :);
       (Tropic.Mag.finish _ _ q25 :)
     exact Classical.byContradiction q26)
  mark_upper a U := by
    induction a using Cover.ind with | label a =>
    rw [a.mark_label]
    have : t.r.Mod (max (a.root.mark U) 0) := a.root.mark_upper U
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ qi3 qi4
     let q2 := max (Scale.R.val (mark a.root U + Cover.gain a U)) 0
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
     let q9 := Tropic.Step.two q5
     let q10 := Scale.R.val (mark a.root U)
     let q11 := Tropic.Op.sub q5 q2 (q10 + Scale.R.val (Cover.gain a U))
     let q12 := Tropic.Op.sub q5 q2 (Tropic.Step.zero q5)
     let q13 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (Cover.gain a U)) (Tropic.fork q5 3 (fun h =>
                                        q10) fun h => q10 + Scale.R.val (Cover.gain a U)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q11) fun h => q12) (Tropic.fork q5 7 (fun h => Tropic.Step.zero q5) (Tropic.fork q5 8 (fun h =>
       Tropic.Op.sub q5 (max q10 0) q10) fun h => max q10 0))) }
     have q14 := Tropic.spot_intro q5 q13 2 (Scale.R.val (Cover.gain a U)) 19 rfl rfl
     have q15 := Tropic.spot_intro q5 q13 4 (q10 + Scale.R.val (Cover.gain a U)) 19 rfl rfl
     have q16 := @Eq.refl (Hy ℝ) (q10 + Scale.R.val (Cover.gain a U))
     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 3 q10 19 rfl rfl) _ _ q14 _ _ q15 q16
     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 5 q11 19 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q5 q13 1 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 _)
     have q19 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
     have q21 := Tropic.spot_intro q5 q13 0 (Tropic.Step.one q5) 19 rfl rfl
     have q22 := Tropic.spot_intro q5 q13 9 (max q10 0) 19 rfl rfl
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q12 _ (Tropic.spot_intro q5 q13 6 q12 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 7 _ 19 rfl rfl) q2 _ (Tropic.spot_intro q5 q13 1 q2 19 rfl rfl)
       (@Tropic.Op.subRow q5 q2 _))) _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 8 _ 19 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 3 q10 19 rfl rfl) _ _ q22 (@Tropic.Op.subRow q5 _ q10)))
     have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18) _ q24
     have q26 := Tropic.spot_intro q5 q13 7 (Tropic.Step.zero q5) 19 rfl rfl
     have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
     have q30 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q12 _ (Tropic.spot_intro q5 q13 6 q12 19 rfl rfl) _ _ q26 q2 _ (Tropic.spot_intro q5 q13 1 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
     have q40 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q12 _ (Tropic.spot_intro q5 q13 6 q12 19 rfl rfl) _ _ q26 q2 _ (Tropic.spot_intro q5 q13 1 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
     have q41 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q40)
     have q42 := Tropic.Lin.ofGood _ _ false q10 false _ _ q26 rfl
     have q43 := Tropic.Lin.plus _ _ _ _ _ q41 (Tropic.Pack.spot (Nat.pow 19 7)) q42
     have q73 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q5 q13 8 _ 19 rfl rfl) (Tropic.Op.maxX q5 q10 (Tropic.Step.zero q5))
     have q101 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
     have q103 := fun (q1 : ¬Scale.Mod t.r q2) => have q33 := (Tropic.Step.cmp_z q5 (Scale.v t.r) q2 (Tropic.Step.one q5) q1 :); have q35 := (fun (q29 : Tropic.Good q5 false false q12) => have q31 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _
       (Tropic.spot_intro q5 q13 6 q12 19 rfl rfl) q29 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Lin.ofGood _ _ false q2 false _ _ q26 rfl) (Tropic.Pack.spot (Nat.pow 19 6)) q31 :);
       (Tropic.Lin.finish q5 q13 false q2 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q13 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
       (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q32) 0
       (@Tropic.checked q5 q13 _ 19 rfl rfl) q33 :) :); have q55 := (fun (q51 : ¬Tropic.Good q5 false false q11) => have q52 := (Tropic.Lin.ofGood _ _ false q2 false _ _ (Tropic.spot_intro q5 q13 6 q12 19 rfl rfl)
       (@Tropic.Op.maxComp q5 _ _ q51) :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Lin.ofGood _ _ false q2 false _ _ q26 rfl) (Tropic.Pack.spot (Nat.pow 19 6)) q52 :);
       (Tropic.Lin.finish q5 q13 false q2 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q13 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
       (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q53) 0
       (@Tropic.checked q5 q13 _ 19 rfl rfl) q33 :) :); have q71 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q55) :); have q72 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q13 5 q11 19 rfl rfl) q71 :);
       have q81 := (fun (q76 : Tropic.Good q5 true true q12) => have q77 := (Tropic.Step.sign_zero _ q12 (@Tropic.Op.maxY q5 _ _) q76 :); have q78 := (Tropic.Lin.ofGood _ _ false q2 false _ _
       (Tropic.spot_intro q5 q13 6 q12 19 rfl rfl) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Lin.ofGood _ _ false q2 false _ _ q26 rfl) (Tropic.Pack.spot (Nat.pow 19 6)) q78 :);
       (Tropic.Lin.finish q5 q13 false q2 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q13 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
       (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q79) 0
       (@Tropic.checked q5 q13 _ 19 rfl rfl) q33 :) :); have q88 := (fun (q20 : Tropic.Cmp q5 q9 q2 q10) => have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 19 rfl rfl) _ _
       (Tropic.spot_intro q5 q13 3 q10 19 rfl rfl) q20 q33 (Tropic.Mag.twoMark q5 (Scale.v t.r)) :); have q49 := (fun (q44 : Tropic.Cmp q5 q9 q10 (Scale.R.val (Cover.gain a U))) => have q45 := (Tropic.Step.cmp_link _ _ _ _ q44
       (Tropic.Step.cmp_link _ _ _ _ q20 q33) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q21 (@Cover.mod_gain _ _ _ _ _ _ _ _ qi3 qi4 qi2 a U) q45 (Tropic.Mag.rootMark q5 (Scale.v t.r)) :);
       have q47 := (Tropic.Mag.plus _ _ _ _ q46 _ (@Tropic.Mag.plus q5 q13 _ _ q38 _ (@Tropic.Mag.weak q5 q13 _ q9 q10 _ (Tropic.spot_intro q5 q13 3 q10 19 rfl rfl) _ _ q14 q44 (Tropic.Step.cmp_link _ _ _ _ q20 q33) (Tropic.Mag.twoMark q5
       (Scale.v t.r)))) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q5 q13 1 q2 19 rfl rfl) q1 q7 _ q47 (@Tropic.checked q5 q13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :) :); have q57 := (fun
       (q50 : Tropic.Cmp q5 q9 q10 q11) => Tropic.Step.cmp_link _ _ _ _ q50 (Tropic.Step.cmp_link _ _ _ _ q20 q33) (Classical.byContradiction q55) :); have q58 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q5 q13 5 q11 19 rfl rfl) q57 :); have q63 := (fun (q39 : ¬Tropic.Cmp q5 q9 q10 q12) => have q59 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q13 6 q12 19 rfl rfl) q39 :);
       have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q58 (Tropic.Pack.spot (Nat.pow 19 6)) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))
       (Tropic.Lin.ofSmall _ _ false _ true _ _ q14 q49) _ q60 :); (Tropic.Lin.finish q5 q13 false q10 false (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q5 q13 3 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))
       (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q61) 0 (@Tropic.checked q5 q13 _ 19 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q20 q33) :) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q13 3 q10 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 6 q12 19 rfl rfl) (Classical.byContradiction q63) (Tropic.Step.cmp_link _ _ _ _ q20 q33) (Tropic.Mag.twoMark q5 (Scale.v t.r)) :); have q68 := (fun
       (q28 : Tropic.Promo q5 true q12 (Scale.R.val (Cover.gain a U))) => have q36 := (Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q28) q35 :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q21
       (@Cover.mod_gain _ _ _ _ _ _ _ _ qi3 qi4 qi2 a U) q36 (Tropic.Mag.rootMark q5 (Scale.v t.r)) :); have q65 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q5 q13 6 q12 19 rfl rfl) _ _ q14 (Tropic.Step.promo_cmp _ _ _ _ q28) q35
       (Tropic.Mag.twoMark q5 (Scale.v t.r)) :); have q66 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q37 _ q38) _ (Tropic.Mag.plus _ _ _ _ q64 _ q65) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _
       (Tropic.spot_intro q5 q13 1 q2 19 rfl rfl) q1 q7 _ q66 (@Tropic.checked q5 q13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :) :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 7))
       (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q26 q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q68) :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q25) _ q69 :);
       have q83 := (fun (q23 : ¬Tropic.Promo q5 true q12 (max q10 0)) => have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q22 q23) (Tropic.Pack.spot
       (Nat.pow 19 8)) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q72 _ q74 :); (Tropic.Lin.finish q5 q13 true q12 true (Tropic.Pack.spot (Nat.pow 19 6))
       (Tropic.spot_intro q5 q13 6 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q75) 0
       (@Tropic.checked q5 q13 _ 19 rfl rfl) q81 :) :); have q84 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q83) :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q21 this (Tropic.Step.cmp_link _ q9 _ _ q84 q35)
       (Tropic.Mag.rootMark q5 (Scale.v t.r)) :); have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q85 _ q38) _ (@Tropic.Mag.plus q5 q13 _ _ q64 _ (@Tropic.Mag.weak q5 q13 _ q9 q12 _
       (Tropic.spot_intro q5 q13 6 q12 19 rfl rfl) _ _ q22 q84 q35 (Tropic.Mag.twoMark q5 (Scale.v t.r)))) :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q5 q13 1 q2 19 rfl rfl) q1 q7 _ q86
       (@Tropic.checked q5 q13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q87 :) :); have q89 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q13 3 q10 19 rfl rfl) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ _ q19
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q89 :); have q93 := (fun (q91 : Tropic.Cmp q5 q9 q2 q11) => Tropic.Step.cmp_link _ _ _ _ q91 q33 (Classical.byContradiction q55) :);
       have q94 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q13 5 q11 19 rfl rfl) q93 :); have q97 := (fun (q8 : ¬Tropic.Cmp q5 q9 q2 (Scale.R.val (Cover.gain a U))) => have q95 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q14 q8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q94 :); (Tropic.Lin.finish q5 q13 false q2 true (Tropic.Pack.spot
       (Nat.pow 19 1)) (@Tropic.spot_intro q5 _ 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Lin.plus _ _ _ _ _ q90 _ q95) 0
       (@Tropic.checked q5 q13 _ 19 rfl rfl) q33 :) :); have q98 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q97) q33 :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q21
       (@Cover.mod_gain _ _ _ _ _ _ _ _ qi3 qi4 qi2 a U) q98 (Tropic.Mag.rootMark q5 (Scale.v t.r)) :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 19 rfl rfl) _ _ q14 (Classical.byContradiction q97) q33
       (Tropic.Mag.twoMark q5 (Scale.v t.r)) :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q5 q13 1 q2 19 rfl rfl) q1 q7 _ (Tropic.Mag.plus _ _ _ _ q99 _ q100) q101 :); (Tropic.Mag.finish _ _ q102 :)
     exact Classical.byContradiction q103)
  red_top a p hp := by
    induction a using Cover.ind with | label a =>
    rw [a.red_label,a.root.red_top hp]
    exact (a.way _).send_top (a.valid hp).surjective
  dim_red a p hp U := (a.free_red hp U).dim
  red_mono a p hp := by
    exact (a.way _).send_mono.comp (a.root.red_mono hp)
  arrow_zero a b := by
    exact a.arrow b (a.root.arrow_zero b.root) (fun _ _ => Portal.maps_zero ..)
  arrow_id a := by
    exact a.arrow a a.root.arrow_id (fun _ _ => Portal.maps_id ..)
  arrow_add hf hg := by
    obtain ⟨_,hf,ef⟩ := hf
    obtain ⟨_,hg,eg⟩ := hg
    exact ⟨_, hf.add hg, fun p hp => (ef p hp).add (eg p hp)⟩
  arrow_neg hf := by
    obtain ⟨_,hf,ef⟩ := hf
    exact ⟨_, hf.neg, fun p hp => (ef p hp).neg⟩
  arrow_comp hg hf := by
    obtain ⟨_,hf,ef⟩ := hf
    obtain ⟨_,hg,eg⟩ := hg
    exact ⟨_, hg.comp hf, fun p hp => (eg p hp).comp (ef p hp)⟩
  arrow_inl a b := by
    exact ⟨_, a.root.arrow_inl b.root, fun p _ => (a.way p).maps_inl (b.way p)⟩
  arrow_inr a b := by
    exact ⟨_, a.root.arrow_inr b.root, fun p _ => (a.way p).maps_inr (b.way p)⟩
  arrow_fst a b := by
    exact ⟨_, a.root.arrow_fst b.root, fun p _ => (a.way p).maps_fst (b.way p)⟩
  arrow_snd a b := by
    exact ⟨_, a.root.arrow_snd b.root, fun p _ => (a.way p).maps_snd (b.way p)⟩
  arrow_red hf p hp U := by
    obtain ⟨_,hf,ef⟩ := hf
    exact (ef p hp).image (hf.red hp U)

namespace Cover

variable (a : Cover W X X') (b : Cover W Y Y')

theorem spec {f g f'} (h : a.root.Spec b.root p f g)
    (hp : (a.way p).Maps (b.way p) g f') :
    a.label.Spec b.label p f f' := by
  apply Spec.of_le (t:=t) h.mem
  rw [prod_label, red_label]
  change ((a.way p).prod (b.way p)).send
    ((a.root ×ᵥ b.root).red p f.graph) ≤ _
  rw [h.graph, Sub.le_iff]
  intro x' hx'
  obtain ⟨x,hx,e⟩ := (Portal.mem_send ..).mp hx'
  obtain ⟨e₁,e₂⟩ := (Portal.sees_prod ..).mp e
  exact Hom.mem_graph.mpr
    ((hp e₁).unique (b.valid h.mem).injective (by rwa [Hom.mem_graph.mp hx]))

end Cover
end Curve
end OAI.NumberTheory.RankCircuits.Square
