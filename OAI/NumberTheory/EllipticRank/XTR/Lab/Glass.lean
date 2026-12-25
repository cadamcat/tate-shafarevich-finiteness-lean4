-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Parse

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

variable {p : G.R} {D : Lab C}

/-- Monotone leak isometry through p. -/
structure Glass (E D : Lab C) (p : G.R) where
  showCut : E.Cut → D.Cut
  legal : Legal showCut
  mono : Monotone showCut
  leak (a b) : (showCut a).leak (showCut b) =ₐ[p] a.leak b


namespace Glass
variable (g : Glass E D p)

/-- Relate to anything coarsely equal to the image. -/
def link (a : E.Cut) (u : D.Cut) := wall p (g.showCut a) = wall p u

theorem bot : g.link ⊥ ⊥ := by
  have e := g.leak ⊤ ⊥
  rw [Cut.leak_eq,Cut.leak_eq] at e
  rw [link,wall_bot,wall_eq_bot]
  simp only [sup_bot_eq,Cut.dim_top,Cut.dim_bot] at e
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := g.showCut ⊥
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Tropic.Step.two q5
   let q7 := Cut.dim q2 - 0
   let q8 := Cut.dim (g.showCut ⊤ ⊔ q2) - Cut.dim q2 - (1 - 0)
   let q10 := Tropic.Step.one q5
   have q12 := @Iff.mp _ (¬Tropic.Cmp q5 p q10 q8) (@Iff.refl _) e
   let q14 := Tropic.Op.sub q5 (Cut.dim (g.showCut ⊤ ⊔ q2)) q10
   let q15 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q7) (Tropic.fork q5 2 (fun h => q14) fun h => q10)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cut.dim
     (g.showCut ⊤ ⊔ q2) - Cut.dim q2) fun h => Cut.dim q2) (Tropic.fork q5 6 (fun h => Cut.dim (g.showCut ⊤ ⊔ q2)) (Tropic.fork q5 7 (fun h => 1 - 0) fun h => Tropic.Step.zero q5))) }
   have q18 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
   have q22 := Tropic.spot_intro q5 q15 8 (Tropic.Step.zero q5) 19 rfl rfl
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 7 (1 - 0) 19 rfl rfl) _ _ q22 _ _ (Tropic.spot_intro q5 q15 3 q10 19 rfl rfl) (Tropic.Op.subRow q5 q10 (Tropic.Step.zero q5))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 4 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 5 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 6 _ 19 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ q23
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q8 _ (Tropic.spot_intro q5 q15 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 7 (1 - 0) 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 4 _ 19 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q15 q14 _ (Tropic.spot_intro q5 q15 2 q14 19 rfl rfl) q10 _ (Tropic.spot_intro q5 q15 3 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 6 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q10))
   have q26 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
   have q27 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) (Tropic.Step.zero q5))
   have q28 := Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q22 q27)
   have q29 := Tropic.spot_intro q5 q15 5 (Cut.dim q2) 19 rfl rfl
   have q30 := Tropic.Lin.ofGood _ _ true q14 false _ _ q29 (@Cut.dim_nonneg G κ C D q2)
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q15 q8 _ (Tropic.spot_intro q5 q15 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 7 (1 - 0) 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 4 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _
     (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q14 _ (Tropic.spot_intro q5 q15 2 q14 19 rfl rfl) q10 _ (Tropic.spot_intro q5 q15 3 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 6 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q10)))
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ q23) _ q35
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q15 _ (@Tropic.Lin.radd q5 q15 q7 _ (Tropic.spot_intro q5 q15 1 q7 19 rfl rfl) _ _ q22 _ _ q29 (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q15 _ _
     (@Tropic.spot_intro q5 q15 4 _ 19 rfl rfl) _ _ q29 _ _ (@Tropic.spot_intro q5 q15 6 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ q36
   have q41 := Tropic.Lin.ofZero _ _ false q7 _ q37
   have q53 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q55 := fun (q1 : ¬AlmostEq p (Cut.dim q2) 0) => have q11 := (fun (q9 : ¬Tropic.Cmp q5 p q10 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q13 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11)
     (Tropic.Step.cmp_z _ _ _ _ q12) :); have q16 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q10 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q7 19 rfl rfl) (Classical.byContradiction q11) (Tropic.Step.cmp_z _ _ _ _ q12)
     (Tropic.Mag.rootMark q5 p) :); have q20 := (fun (q3 : Tropic.Cmp q5 q6 q7 q8) => have q17 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q8 19 rfl rfl) q3 q13
     (Tropic.Mag.twoMark q5 p) :); have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q10 19 rfl rfl) q12 (Tropic.Step.cmp_link _ _ _ _ q3 q13) _
     (Tropic.Mag.plus _ _ _ _ q16 _ q17) q18 :); (Tropic.Mag.finish _ _ q19 :) :); have q38 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 0 q8 19 rfl rfl) q20 :); have q43 := (fun (q34 : ¬Tropic.Cmp q5 q6 q7 q14) =>
     have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q15 2 q14 19 rfl rfl) q34 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q38 (Tropic.Pack.spot
     (Nat.pow 19 2)) q39 :); (Tropic.Lin.finish q5 q15 false q7 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q15 1 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.spot
     (Nat.pow 19 2)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q40) 0 (@Tropic.checked q5 q15 _ 19 rfl rfl) q13 :) :); have q46 := (fun (q33 : Tropic.Good q5 true false q14) => have q44 := (Tropic.Step.sign_zero _ _ q33 (@Iff.mp _ _
     (@Tropic.Op.leSub q5 _ q10) (@Cut.unit G κ C D _)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q13 q44 :) :); have q48 := (fun (q21 : ¬Tropic.Promo q5 false q14 q8) =>
     have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q8 19 rfl rfl) q21 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) q30 (Tropic.Pack.spot (Nat.pow 19 0)) q31 :);
     (Tropic.Lin.finish q5 q15 true q14 false (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q5 q15 2 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot
     (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q32) 0 (@Tropic.checked q5 q15 _ 19 rfl rfl) q46 :) :);
     have q49 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48) :); have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q13 :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q15 1 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q14 19 rfl rfl) (Classical.byContradiction q43) q13 (Tropic.Mag.rootMark q5 q6) :); have q52 := (Tropic.Mag.weak _ _ _ q6 _ _
     (Tropic.spot_intro q5 q15 2 q14 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q8 19 rfl rfl) q49 q50 (Tropic.Mag.rootMark q5 q6) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q8 19 rfl rfl) _ _
     (Tropic.spot_intro q5 q15 1 q7 19 rfl rfl) q20 (Tropic.Step.cmp_link _ q6 _ _ q49 q50) _ (Tropic.Mag.plus _ _ _ _ q51 _ q52) q53 :); (Tropic.Mag.finish _ _ q54 :)
   exact Classical.byContradiction q55)

theorem dim (a) : (g.showCut a).dim =ₐ[p] a.dim := by
  have e := g.leak a ⊥
  rw [Cut.leak_def,Cut.leak_def,
    inf_eq_right.mpr (g.mono bot_le),inf_bot_eq] at e
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Cut.dim (g.showCut a)
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Tropic.Step.two q5
   let q7 := q2 - Cut.dim a
   let q8 := Cut.dim (g.showCut ⊥) - Cut.dim (κ := κ) (C := C) (E := D) ⊥
   let q9 := Tropic.Step.one q5
   let q10 := q2 - Cut.dim (g.showCut ⊥) - (Cut.dim a - Cut.dim (κ := κ) (C := C) (E := E) ⊥)
   let q11 := @Tropic.Basis.mk q5 (nat_lit 21) (@Tropic.fork q5 (nat_lit 4) (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => Cut.dim a) fun h => q2)))
     (@Tropic.fork q5 (nat_lit 7) (@Tropic.fork q5 (nat_lit 5) (fun h => q2 - Cut.dim (g.showCut ⊥)) (@Tropic.fork q5 (nat_lit 6) (fun h => Cut.dim (g.showCut ⊥)) (fun (h : ℕ) => @HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Cut.dim a)
     (@Cut.dim G κ C E ⊥)))) (@Tropic.fork q5 (nat_lit 8) (fun (h : ℕ) => @Cut.dim G κ C E ⊥) (@Tropic.fork q5 (nat_lit 9) (fun h => q10) (fun (h : ℕ) => @Cut.dim G κ C D ⊥)))))
   have q12 := Tropic.spot_intro q5 q11 3 (Cut.dim a) 21 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 2 q7 21 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro q5 q11 4 q2 21 rfl rfl) (Tropic.Op.subRow q5 q2 (Cut.dim a))
   have q14 := Tropic.spot_intro q5 q11 6 (Cut.dim (g.showCut ⊥)) 21 rfl rfl
   have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q11 5 _ 21 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q5 q11 4 q2 21 rfl rfl) (Tropic.Op.subRow q5 q2 (Cut.dim (g.showCut ⊥)))
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 7 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 8 _ 21 rfl rfl) _ _ q12 (@Tropic.Op.subRow q5 _ _))) _
     (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.radd q5 q11 q10 _ (@Tropic.spot_intro q5 q11 9 q10 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 7 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 5 _ 21 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _
     (@Tropic.Lin.radd q5 q11 q8 _ (@Tropic.spot_intro q5 q11 0 q8 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 10 _ 21 rfl rfl) _ _ q14 (@Tropic.Op.subRow q5 _ _)))
   have q18 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
   have q19 := Tropic.spot_intro q5 q11 8 (Cut.dim (κ := κ) (C := C) (E := E) ⊥) 21 rfl rfl
   have q20 := Tropic.Lin.ofGood q5 q11 false q7 false (Cut.dim (κ := κ) (C := C) (E := E) ⊥) (Tropic.Pack.spot (Nat.pow 21 8)) q19 (@Cut.dim_bot G κ C E)
   have q21 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.spot (Nat.pow 21 8)) q20
   have q25 := @Iff.mp _ (¬Tropic.Cmp q5 p q9 q8) (@Iff.refl _) (wall_dim (@bot G κ C E p D g))
   have q27 := @Iff.mp _ (¬Tropic.Cmp q5 p q9 q10) (@Iff.refl _) e
   have q30 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q34 := Tropic.spot_intro q5 q11 10 (Cut.dim (κ := κ) (C := C) (E := D) ⊥) 21 rfl rfl
   have q35 := Tropic.Lin.ofGood q5 q11 false q7 true (Cut.dim (κ := κ) (C := C) (E := D) ⊥) (Tropic.Pack.spot (Nat.pow 21 10)) q34 (@Cut.dim_bot G κ C D)
   have q43 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q45 := fun (q1 : ¬AlmostEq p q2 (Cut.dim a)) => have q24 := (fun (q23 : ¬Tropic.Cmp q5 p q9 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24)
     (Tropic.Step.cmp_z _ _ _ _ q25) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q9 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q7 21 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q25)
     (Tropic.Mag.rootMark q5 p) :); have q32 := (fun (q22 : Tropic.Cmp q5 q6 q7 q10) => have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 2 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 9 q10 21 rfl rfl) q22 q26
     (Tropic.Mag.twoMark q5 p) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 9 q10 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q9 21 rfl rfl) q27 (Tropic.Step.cmp_link _ _ _ _ q22 q26) _
     (Tropic.Mag.plus _ _ _ _ q28 _ q29) q30 :); (Tropic.Mag.finish _ _ q31 :) :); have q33 := (Tropic.Lin.ofSmall q5 q11 false q7 true q10 (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro q5 q11 9 q10 21 rfl rfl) q32 :);
     have q40 := (fun (q3 : ¬Tropic.Cmp q5 q6 q7 q8) => have q36 := (Tropic.Lin.ofSmall q5 q11 false q7 true q8 (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q5 q11 0 q8 21 rfl rfl) q3 :); have q37 := (Tropic.Lin.plus q5 q11 false q7
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q36 :); have q38 := (Tropic.Lin.plus q5 q11 false q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q33
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) q37 :); (Tropic.Lin.finish q5 q11 false q7 true (Tropic.Pack.spot (Nat.pow 21 2))
     (@Tropic.spot_intro q5 _ 2 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot
     (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot
     (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))))) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q38) 0 (@Tropic.checked q5 q11 _ 21 rfl rfl) q26 :) :); have q41 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q40) q26 :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 2 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q8 21 rfl rfl) (Classical.byContradiction q40) q26
     (Tropic.Mag.twoMark q5 p) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q9 21 rfl rfl) q25 q41 _ (Tropic.Mag.plus _ _ _ _ q28 _ q42) q43 :);
     (Tropic.Mag.finish _ _ q44 :)
   exact Classical.byContradiction q45)

theorem top : g.link ⊤ ⊤ := by
  rw [link,wall_top,wall_eq_top, ← Cut.dim_top (E:=E)]
  exact g.dim _

theorem match_dim {a u} (x : g.link a u) : u.dim =ₐ[p] a.dim :=
  (wall_dim x).symm.trans (g.dim _)

theorem show_inf (a b) :
    wall p (g.showCut (a ⊓ b)) = wall p (g.showCut a ⊓ g.showCut b) := by
  apply wall_eq_of_dim (wall_mono p (le_inf (g.mono inf_le_left) (g.mono inf_le_right)))
  have e := g.leak a b; rw [Cut.leak_def,Cut.leak_def] at e
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := g.showCut a
   let q3 := Cut.dim (q2 ⊓ g.showCut b)
   let q4 := Cut.dim (g.showCut (a ⊓ b))
   have q6 := @Scale.instIsStrictOrderedRingR G
   let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
   let q8 := q3 - q4
   let q9 := max q8 0
   let q10 := Tropic.Step.zero q7
   let q11 := Tropic.Op.sub q7 q9 q10
   let q12 := Cut.dim (a ⊓ b)
   let q13 := Cut.dim (g.showCut (a ⊓ b)) - q12
   let q14 := Tropic.Step.one q7
   let q15 := Cut.dim q2
   let q16 : (Tropic.Basis q7) := { base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q14) (Tropic.fork q7 2 (fun h => q9) fun h => q11)) (Tropic.fork q7 5 (Tropic.fork q7 4
                                      (fun h => q8) fun h => q4) (Tropic.fork q7 6 (fun h => q3) fun h => Tropic.Op.sub q7 q9 q8))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q10) fun h => q15 - Cut.dim
     (q2 ⊓ g.showCut b)) (Tropic.fork q7 10 (fun h => q15) fun h => Cut.dim a - q12)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q12) fun h => Cut.dim a) (Tropic.fork q7 14 (fun h => q15 - Cut.dim
     (q2 ⊓ g.showCut b) - (Cut.dim a - q12)) fun h => q15 - Cut.dim a))) }
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 4 q8 31 rfl rfl) _ _ (Tropic.spot_intro q7 q16 5 q4 31 rfl rfl) _ _ (Tropic.spot_intro q7 q16 6 q3 31 rfl rfl) (Tropic.Op.subRow q7 q3 q4)
   have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q16 7 _ 31 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q8 31 rfl rfl) _ _ (Tropic.spot_intro q7 q16 2 q9 31 rfl rfl) (Tropic.Op.subRow q7 q9 q8)
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q11 _ (@Tropic.spot_intro q7 q16 3 q11 31 rfl rfl) q10 _ (@Tropic.spot_intro q7 q16 8 q10 31 rfl rfl) q9 _
     (Tropic.spot_intro q7 q16 2 q9 31 rfl rfl) (@Tropic.Op.subRow q7 q9 q10))) _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 9 _ 31 rfl rfl) q3 _ (Tropic.spot_intro q7 q16 6 q3 31 rfl rfl) q15 _
     (@Tropic.spot_intro q7 q16 10 q15 31 rfl rfl) (@Tropic.Op.subRow q7 q15 q3)))
   have q21 := Tropic.spot_intro q7 q16 11 (Cut.dim a - q12) 31 rfl rfl
   have q22 := Tropic.spot_intro q7 q16 13 (Cut.dim a) 31 rfl rfl
   have q23 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q7 q16 12 q12 31 rfl rfl) _ _ q22 (Tropic.Op.subRow q7 (Cut.dim a) q12)
   have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 14 _ 31 rfl rfl) _ _ q21 _ _ (@Tropic.spot_intro q7 q16 9 _ 31 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q25 := Tropic.spot_intro q7 q16 15 (q15 - Cut.dim a) 31 rfl rfl
   have q26 := Tropic.Lin.radd _ _ _ _ q25 _ _ q22 _ _ (Tropic.spot_intro q7 q16 10 q15 31 rfl rfl) (Tropic.Op.subRow q7 q15 (Cut.dim a))
   have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q13 _ (@Tropic.spot_intro q7 q16 0 q13 31 rfl rfl) q12 _ (Tropic.spot_intro q7 q16 12 q12 31 rfl rfl) q4 _
     (Tropic.spot_intro q7 q16 5 q4 31 rfl rfl) (@Tropic.Op.subRow q7 q4 q12)))
   have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ (Tropic.Lin.rzPlus _ _ _ q24 _ q27)
   have q29 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q10)
   have q30 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q16 8 q10 31 rfl rfl) q29
   let q33 := Tropic.Step.two q7
   have q34 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q11 _ (@Tropic.spot_intro q7 q16 3 q11 31 rfl rfl) q10 _ (Tropic.spot_intro q7 q16 8 q10 31 rfl rfl) q9 _
     (Tropic.spot_intro q7 q16 2 q9 31 rfl rfl) (@Tropic.Op.subRow q7 q9 q10)))
   have q35 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q7 q16 8 q10 31 rfl rfl) rfl
   have q40 := @Iff.mp _ (¬Tropic.Cmp q7 p q14 q13) (@Iff.refl _) (@dim G κ C E p D g (a ⊓ b))
   have q73 := Tropic.checked q7 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))))) 31 rfl rfl
   have q75 := fun (q1 : ¬AlmostLE p q3 q4) => have q39 := (fun (q38 : ¬Tropic.Cmp q7 p q14 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q38) :); have q41 := (Tropic.Step.cmp_link q7 p q14 q9 (Classical.byContradiction q39)
     (Tropic.Step.cmp_z _ _ _ _ q40) :); have q43 := (fun (q32 : ¬Tropic.Cmp q7 q33 q9 q11) => have q36 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q16 3 q11 31 rfl rfl) q32 :); have q37 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 31 8)) q35 (Tropic.Pack.spot (Nat.pow 31 3)) q36 :); (Tropic.Lin.finish q7 q16 false q9 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q7 q16 2 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot
     (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q37) 0 (@Tropic.checked q7 q16 _ 31 rfl rfl) q41 :) :); have q45 := (fun (q31 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q9 q8)) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q43) q41 (Tropic.Op.maxComp q7 q8 q10 q31) :); have q46 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q45) :); have q47 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
     (@Tropic.spot_intro q7 q16 7 _ 31 rfl rfl) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 8)) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q11 _ q28) _ q48 :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 1 q14 31 rfl rfl) _ _ (Tropic.spot_intro q7 q16 2 q9 31 rfl rfl) (Classical.byContradiction q39)
     (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.rootMark q7 p) :); have q54 := (fun (q50 : Tropic.Promo q7 false q11 (q15 - Cut.dim (q2 ⊓ g.showCut b) - (Cut.dim a - q12))) => have q52 := (Tropic.Mag.plus _ _ _ _ q51 _
     (@Tropic.Mag.plus q7 q16 p _ (@Tropic.Mag.weak q7 q16 p q33 q9 _ (Tropic.spot_intro q7 q16 2 q9 31 rfl rfl) q11 _ (Tropic.spot_intro q7 q16 3 q11 31 rfl rfl) (Classical.byContradiction q43) q41 (@Tropic.Mag.twoMark q7 p)) _
     (@Tropic.Mag.weak q7 q16 p q33 q11 _ (Tropic.spot_intro q7 q16 3 q11 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 14 _ 31 rfl rfl) (@Tropic.Step.promo_cmp q7 q11 _ _ q50) (@Tropic.Step.cmp_link q7 q33 q9 q11
     (Classical.byContradiction q43) q41) (@Tropic.Mag.twoMark q7 p))) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q16 14 _ 31 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q14 31 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) e) (@Tropic.Step.cmp_link q7 q33 q11 _ (@Tropic.Step.promo_cmp q7 q11 _ _ q50) (@Tropic.Step.cmp_link q7 q33 q9 q11 (Classical.byContradiction q43) q41)) _ q52 (@Tropic.checked q7 q16 _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ q53 :) :); have q55 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q16 14 _ 31 rfl rfl) q54 :); have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q41 :); have q61 := (fun
     (q56 : Tropic.Promo q7 true q11 (q15 - Cut.dim a)) => have q58 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q56) q57 :); have q59 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.plus q7 q16 p _
     (@Tropic.Mag.weak q7 q16 p q33 q9 _ (Tropic.spot_intro q7 q16 2 q9 31 rfl rfl) q11 _ (Tropic.spot_intro q7 q16 3 q11 31 rfl rfl) (Classical.byContradiction q43) q41 (@Tropic.Mag.twoMark q7 p)) _ (@Tropic.Mag.weak q7 q16 p q33 q11 _
     (Tropic.spot_intro q7 q16 3 q11 31 rfl rfl) _ _ q25 (Tropic.Step.promo_cmp _ _ _ _ q56) q57 (@Tropic.Mag.twoMark q7 p))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q7 q16 1 q14 31 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@dim G κ C E p D g a)) q58 _ q59 (@Tropic.checked q7 q16 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q68 := (fun (q65 : Tropic.Good q7 true true q11) => have q66 := (Tropic.Step.sign_zero _ q11
     (Tropic.Op.maxY q7 q8 q10) q65 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q41 q66 :) :); have q70 := (fun (q5 : ¬Tropic.Promo q7 false q11 q13) => have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q16 0 q13 31 rfl rfl) q5 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q25 q61) (Tropic.Pack.spot (Nat.pow 31 0)) q62 :);
     have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 14)) q55 _ q63 :); (Tropic.Lin.finish q7 q16 true q11 true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro q7 _ 3 q11 31 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9))
     (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.spot (Nat.pow 31 0))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q64) 0
     (@Tropic.checked q7 q16 _ 31 rfl rfl) q68 :) :); have q71 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70) :); have q72 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.plus q7 q16 p _ (@Tropic.Mag.weak q7 q16 p q33 q9 _
     (Tropic.spot_intro q7 q16 2 q9 31 rfl rfl) q11 _ (Tropic.spot_intro q7 q16 3 q11 31 rfl rfl) (Classical.byContradiction q43) q41 (@Tropic.Mag.twoMark q7 p)) _ (@Tropic.Mag.weak q7 q16 p q33 q11 _
     (Tropic.spot_intro q7 q16 3 q11 31 rfl rfl) q13 _ (Tropic.spot_intro q7 q16 0 q13 31 rfl rfl) q71 q57 (@Tropic.Mag.twoMark q7 p))) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q13 31 rfl rfl) _ _
     (Tropic.spot_intro q7 q16 1 q14 31 rfl rfl) q40 (Tropic.Step.cmp_link _ q33 _ _ q71 q57) _ q72 q73 :); (Tropic.Mag.finish _ _ q74 :)
   exact Classical.byContradiction q75)

theorem show_sup (a b) :
    wall p (g.showCut (a ⊔ b)) = wall p (g.showCut a ⊔ g.showCut b) := by
  symm; apply wall_eq_of_dim (wall_mono p (sup_le (g.mono le_sup_left) (g.mono le_sup_right)))
  have e := g.leak a b; rw [Cut.leak_eq,Cut.leak_eq] at e
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Cut.dim (g.showCut (a ⊔ b))
   let q3 := g.showCut b
   let q4 := Cut.dim (g.showCut a ⊔ q3)
   have q6 := @Scale.instIsStrictOrderedRingR G
   let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
   let q8 := q2 - q4
   let q9 := max q8 0
   let q10 := Tropic.Step.zero q7
   let q11 := Tropic.Op.sub q7 q9 q10
   let q12 := Cut.dim (a ⊔ b)
   let q13 := Cut.dim (g.showCut (a ⊔ b)) - q12
   let q14 := Tropic.Step.one q7
   let q15 : (Tropic.Basis q7) := { base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q14) (Tropic.fork q7 2 (fun h => q9) fun h => q11)) (Tropic.fork q7 5 (Tropic.fork q7 4
                                      (fun h => q8) fun h => q4) (Tropic.fork q7 6 (fun h => q2) fun h => Tropic.Op.sub q7 q9 q8))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q10) fun h => Cut.dim
     (g.showCut a ⊔ q3) - Cut.dim q3) (Tropic.fork q7 10 (fun h => Cut.dim q3) fun h => q12 - Cut.dim b)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Cut.dim b) fun h => q12) (Tropic.fork q7 14 (fun h => Cut.dim
     (g.showCut a ⊔ q3) - Cut.dim q3 - (q12 - Cut.dim b)) fun h => Cut.dim q3 - Cut.dim b))) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 4 q8 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 5 q4 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 6 q2 31 rfl rfl) (Tropic.Op.subRow q7 q2 q4)
   have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q15 7 _ 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 4 q8 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 2 q9 31 rfl rfl) (Tropic.Op.subRow q7 q9 q8)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 q11 _ (@Tropic.spot_intro q7 q15 3 q11 31 rfl rfl) q10 _ (@Tropic.spot_intro q7 q15 8 q10 31 rfl rfl) q9 _
     (Tropic.spot_intro q7 q15 2 q9 31 rfl rfl) (@Tropic.Op.subRow q7 q9 q10))) _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 9 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 10 _ 31 rfl rfl) q4 _
     (Tropic.spot_intro q7 q15 5 q4 31 rfl rfl) (@Tropic.Op.subRow q7 q4 _)))
   have q20 := Tropic.spot_intro q7 q15 11 (q12 - Cut.dim b) 31 rfl rfl
   have q21 := Tropic.spot_intro q7 q15 12 (Cut.dim b) 31 rfl rfl
   have q22 := Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ (Tropic.spot_intro q7 q15 13 q12 31 rfl rfl) (Tropic.Op.subRow q7 q12 (Cut.dim b))
   have q23 := Tropic.Lin.rzPlus _ _ _ q22 _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 14 _ 31 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q7 q15 9 _ 31 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 13 q12 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 6 q2 31 rfl rfl) (Tropic.Op.subRow q7 q2 q12)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 15 _ 31 rfl rfl) _ _ q21 _ _ (@Tropic.spot_intro q7 q15 10 _ 31 rfl rfl) (@Tropic.Op.subRow q7 _ _))) _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19) _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
   have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q10)
   have q28 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q15 8 q10 31 rfl rfl) q27
   let q31 := Tropic.Step.two q7
   have q32 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 q11 _ (@Tropic.spot_intro q7 q15 3 q11 31 rfl rfl) q10 _ (Tropic.spot_intro q7 q15 8 q10 31 rfl rfl) q9 _
     (Tropic.spot_intro q7 q15 2 q9 31 rfl rfl) (@Tropic.Op.subRow q7 q9 q10)))
   have q33 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q7 q15 8 q10 31 rfl rfl) rfl
   have q38 := @Iff.mp _ (¬Tropic.Cmp q7 p q14 q13) (@Iff.refl _) (@dim G κ C E p D g (a ⊔ b))
   have q54 := Tropic.spot_intro q7 q15 15 (Cut.dim q3 - Cut.dim b) 31 rfl rfl
   have q72 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))))) 31 rfl rfl
   have q74 := fun (q1 : ¬AlmostLE p q2 q4) => have q37 := (fun (q36 : ¬Tropic.Cmp q7 p q14 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q39 := (Tropic.Step.cmp_link q7 p q14 q9 (Classical.byContradiction q37)
     (Tropic.Step.cmp_z _ _ _ _ q38) :); have q41 := (fun (q30 : ¬Tropic.Cmp q7 q31 q9 q11) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q15 3 q11 31 rfl rfl) q30 :); have q35 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 31 8)) q33 (Tropic.Pack.spot (Nat.pow 31 3)) q34 :); (Tropic.Lin.finish q7 q15 false q9 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q7 q15 2 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot
     (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q35) 0 (@Tropic.checked q7 q15 _ 31 rfl rfl) q39 :) :); have q43 := (fun (q29 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q9 q8)) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q41) q39 (Tropic.Op.maxComp q7 q8 q10 q29) :); have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
     (@Tropic.spot_intro q7 q15 7 _ 31 rfl rfl) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 8)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q11 _ q26) _ q46 :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q14 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 2 q9 31 rfl rfl) (Classical.byContradiction q37)
     (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.rootMark q7 p) :); have q52 := (fun (q48 : Tropic.Promo q7 false q11 (Cut.dim (g.showCut a ⊔ q3) - Cut.dim q3 - (q12 - Cut.dim b))) => have q50 := (Tropic.Mag.plus _ _ _ _ q49 _
     (@Tropic.Mag.plus q7 q15 p _ (@Tropic.Mag.weak q7 q15 p q31 q9 _ (Tropic.spot_intro q7 q15 2 q9 31 rfl rfl) q11 _ (Tropic.spot_intro q7 q15 3 q11 31 rfl rfl) (Classical.byContradiction q41) q39 (@Tropic.Mag.twoMark q7 p)) _
     (@Tropic.Mag.weak q7 q15 p q31 q11 _ (Tropic.spot_intro q7 q15 3 q11 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 14 _ 31 rfl rfl) (@Tropic.Step.promo_cmp q7 q11 _ _ q48) (@Tropic.Step.cmp_link q7 q31 q9 q11
     (Classical.byContradiction q41) q39) (@Tropic.Mag.twoMark q7 p))) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q15 14 _ 31 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q14 31 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) e) (@Tropic.Step.cmp_link q7 q31 q11 _ (@Tropic.Step.promo_cmp q7 q11 _ _ q48) (@Tropic.Step.cmp_link q7 q31 q9 q11 (Classical.byContradiction q41) q39)) _ q50 (@Tropic.checked q7 q15 _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q15 14 _ 31 rfl rfl) q52 :); have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 :); have q60 := (fun
     (q55 : Tropic.Promo q7 false q11 (Cut.dim q3 - Cut.dim b)) => have q57 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q55) q56 :); have q58 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.plus q7 q15 p _
     (@Tropic.Mag.weak q7 q15 p q31 q9 _ (Tropic.spot_intro q7 q15 2 q9 31 rfl rfl) q11 _ (Tropic.spot_intro q7 q15 3 q11 31 rfl rfl) (Classical.byContradiction q41) q39 (@Tropic.Mag.twoMark q7 p)) _ (@Tropic.Mag.weak q7 q15 p q31 q11 _
     (Tropic.spot_intro q7 q15 3 q11 31 rfl rfl) _ _ q54 (Tropic.Step.promo_cmp _ _ _ _ q55) q56 (@Tropic.Mag.twoMark q7 p))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ (Tropic.spot_intro q7 q15 1 q14 31 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@dim G κ C E p D g b)) q57 _ q58 (@Tropic.checked q7 q15 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :); have q67 := (fun (q64 : Tropic.Good q7 true true q11) => have q65 := (Tropic.Step.sign_zero _ q11
     (Tropic.Op.maxY q7 q8 q10) q64 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 q65 :) :); have q69 := (fun (q5 : ¬Tropic.Promo q7 true q11 q13) => have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q15 0 q13 31 rfl rfl) q5 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q54 q60) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q61 :);
     have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 14)) q53 _ q62 :); (Tropic.Lin.finish q7 q15 true q11 true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro q7 _ 3 q11 31 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9))
     (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q63) 0
     (@Tropic.checked q7 q15 _ 31 rfl rfl) q67 :) :); have q70 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69) :); have q71 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.plus q7 q15 p _ (@Tropic.Mag.weak q7 q15 p q31 q9 _
     (Tropic.spot_intro q7 q15 2 q9 31 rfl rfl) q11 _ (Tropic.spot_intro q7 q15 3 q11 31 rfl rfl) (Classical.byContradiction q41) q39 (@Tropic.Mag.twoMark q7 p)) _ (@Tropic.Mag.weak q7 q15 p q31 q11 _
     (Tropic.spot_intro q7 q15 3 q11 31 rfl rfl) q13 _ (Tropic.spot_intro q7 q15 0 q13 31 rfl rfl) q70 q56 (@Tropic.Mag.twoMark q7 p))) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q13 31 rfl rfl) _ _
     (Tropic.spot_intro q7 q15 1 q14 31 rfl rfl) q38 (Tropic.Step.cmp_link _ q31 _ _ q70 q56) _ q71 q72 :); (Tropic.Mag.finish _ _ q73 :)
   exact Classical.byContradiction q74)

theorem parse : Parse p p g.link where
  top := g.top
  bot := g.bot
  inf x y := (g.show_inf ..).trans (congrArg₂ (· ⊓ ·) x y)
  sup x y := (g.show_sup ..).trans (congrArg₂ (· ⊔ ·) x y)
  mono {a b _ _} x y h := by
    unfold link at x y
    rw [← x, ← y,wall_le]; (set_option backward.isDefEq.respectTransparency false in
                            have q3 := @Scale.instIsStrictOrderedRingR G
                            let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                            let q5 := Cut.leak (g.showCut a) (g.showCut b)
                            let q6 := q5 - Cut.leak a b
                            let q8 := Tropic.Step.two q4
                            let q10 := Tropic.Step.one q4
                            have q12 := @Iff.mp _ (¬Tropic.Cmp q4 p q10 q6) (@Iff.refl _) (@leak G κ C E D p g a b)
                            let q14 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q10) (Tropic.fork q4 2 (fun h => q5) fun h => Cut.leak a b) }
                            have q15 := Tropic.spot_intro q4 q14 3 (Cut.leak a b) 7 rfl rfl
                            have q16 := @Iff.mp _ (¬Tropic.Cmp q4 p q10 (Cut.leak a b)) (Iff.refl (¬Grow p 1 (Cut.leak a b))) (Iff.mp (@wall_le G κ C E p a b) h)
                            have q19 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                            have q33 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                            have q35 := fun (q1 : ¬Cut.Below p (g.showCut a) (g.showCut b)) => have q11 := (fun (q9 : ¬Tropic.Cmp q4 p q10 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q13 := (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q11) (Tropic.Step.cmp_z _ _ _ _ q12) :); have q17 := (Tropic.Mag.weak q4 q14 p p q10 (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q4 q14 1 q10 7 rfl rfl) q5 (Tropic.Pack.spot
                              (Nat.pow 7 2)) (Tropic.spot_intro q4 q14 2 q5 7 rfl rfl) (Classical.byContradiction q11) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rootMark q4 p) :); have q21 := (fun (q7 : Tropic.Cmp q4 q8 q5
                              (Cut.leak a b)) => have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 2 q5 7 rfl rfl) _ _ q15 q7 q13 (Tropic.Mag.twoMark q4 p) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _
                              (Tropic.spot_intro q4 q14 1 q10 7 rfl rfl) q16 (Tropic.Step.cmp_link _ _ _ _ q7 q13) _ (Tropic.Mag.plus _ _ _ _ q17 _ q18) q19 :); (Tropic.Mag.finish _ _ q20 :) :); have q28 := (fun
                              (q25 : Tropic.Good q4 true true q5) => have q26 := (Tropic.Step.sign_zero q4 q5 (@Cut.nonneg G κ C D (g.showCut a) (g.showCut b)) q25 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11)
                              (Tropic.Step.cmp_z _ _ _ _ q12) q26 :) :); have q30 := (fun (q2 : ¬Tropic.Promo q4 true q5 q6) => have q22 := (Tropic.Lin.ofNotPromo q4 q14 q5 true q6 (Tropic.Pack.spot (Nat.pow 7 0))
                              (Tropic.spot_intro q4 q14 0 q6 7 rfl rfl) q2 :); have q23 := (Tropic.Lin.plus q4 q14 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q21)
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q22 :); have q24 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q5 _ (@Tropic.Lin.radd q4 _ q6 _ (@Tropic.spot_intro q4 _ 0 q6 7 rfl rfl) _ _
                              (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) (@Tropic.Op.subRow q4 q5 _))) _ q23 :); (Tropic.Lin.finish q4 q14 true q5 true (Tropic.Pack.spot (Nat.pow 7 2))
                              (@Tropic.spot_intro q4 _ 2 q5 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q24 0 (@Tropic.checked q4 q14 _ 7 rfl rfl) q28 :) :);
                              have q31 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30) :); have q32 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q4 q14 2 q5 7 rfl rfl) _ _
                              (Tropic.spot_intro q4 q14 0 q6 7 rfl rfl) q31 q13 (Tropic.Mag.twoMark q4 p) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q6 7 rfl rfl) _ _
                              (Tropic.spot_intro q4 q14 1 q10 7 rfl rfl) q12 (Tropic.Step.cmp_link _ q8 _ _ q31 q13) _ (Tropic.Mag.plus _ _ _ _ q17 _ q32) q33 :); (Tropic.Mag.finish _ _ q34 :)
                            exact Classical.byContradiction q35)

def cable : Cable E p D p 1 where
  aligned := by (set_option backward.isDefEq.respectTransparency false in
                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                 let q5 := Tropic.Step.one q4
                 have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.R.val p) fun h => Tropic.Step.cost q4 (Scale.R.val p)) }) 0 q5 7 rfl rfl
                 have q10 := Tropic.Mag.ofUnit _ _ (Scale.R.val p) _ (Tropic.Mag.ofOne _ _ _ q9)
                 have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.R.val p) fun h => Tropic.Step.cost q4 (Scale.R.val p)) }) 2 (Tropic.Step.cost q4
                   (Scale.R.val p)) 7 rfl rfl
                 have q12 := Tropic.Mag.marked _ _ _ _ _ q11 (Tropic.Mag.rootMark q4 (Scale.R.val p))
                 have q16 := fun (q1 : ¬(Grow (Scale.R.val p) (Scale.R.val p) 1 ∧ Grow (Scale.R.val p) (Scale.R.val p) 1)) => have q7 := (fun (q2 : Tropic.Cmp q4 (Scale.R.val p) (Scale.R.val p) q5) => have q6 := (@And.intro (Grow
                   (Scale.R.val p) (Scale.R.val p) 1) (Grow (Scale.R.val p) (Scale.R.val p) 1) q2 q2 :); (q1 q6 :) :); have q8 := (Tropic.Step.cmp_link q4 (Scale.v G) (Scale.R.val p) q5 (@Scale.R.mod G p) (Tropic.Step.cmp_z _ _ _ _ q7) :);
                   have q13 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ _ q11 (Tropic.Step.cost_lb q4 (Scale.R.val p)) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q4
                   (Scale.R.val p)) :); have q14 := (Tropic.Mag.plus _ _ _ _ q10 _ (Tropic.Mag.plus _ _ _ _ q12 _ q13) :); have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                   (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q7 q8 _ q14 (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q15 :)
                 exact Classical.byContradiction q16)
  link := g.link
  bot := g.bot
  top := g.top
  go := g.parse.go
  budget := by (set_option backward.isDefEq.respectTransparency false in
                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                let q4 := Tropic.Step.one q3
                let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                have q9 := fun (q7 : ¬Tropic.Good q3 true false q4) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q7)
                have q13 := fun (q1 : @Not (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Grow (Scale.R.val p) 1 1))) => have q11 := (fun (q6 : Tropic.Cmp q3 (Scale.R.val p) q4 q4) => have q10 := (@And.intro (@LE.le (NSA.Obj.El
                  (fixed ℝ)) _ 0 1) (Grow (Scale.R.val p) 1 1) (Classical.byContradiction q9) q6 :); (q1 q10 :) :); have q12 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _
                  (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q11 (Tropic.Step.cmp_z _ _ _ _ q11) _ (Tropic.Mag.zero q3 q5 (Scale.R.val p)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q12 :)
                exact Classical.byContradiction q13)
  len x := by (set_option backward.isDefEq.respectTransparency false in
               rename_i qi1 qi2
               let q2 := Scale.R.val (Cut.dim qi2)
               let q3 := 1 * Scale.R.val (Cut.dim qi1)
               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
               let q6 := Tropic.Step.one q5
               have q7 := Tropic.Op.scaleMul _ q6 (Scale.R.val (Cut.dim qi1)) q3 _ _ rfl (Tropic.Op.oneRow q5)
               let q8 := q2 - q3
               let q9 := max q8 0
               let q10 := Tropic.Step.zero q5
               let q11 := Tropic.Op.sub q5 q9 q10
               let q12 := q2 - Scale.R.val (Cut.dim qi1)
               let q13 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q3) fun h => Scale.R.val (Cut.dim qi1)) (Tropic.fork q5 2 (fun h => q8) (Tropic.fork q5 3 (fun h => q2)
                                                  fun h => Tropic.Op.sub q5 q9 q8))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q9) fun h => q11) (Tropic.fork q5 7 (fun h => q10) (Tropic.fork q5 8 (fun h => q12) fun h => q6))) }
               have q14 := Tropic.spot_intro q5 q13 1 (Scale.R.val (Cut.dim qi1)) 19 rfl rfl
               have q15 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q13 0 q3 19 rfl rfl) _ _ q14 _ _ q7
               have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 2 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q3 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q2 19 rfl rfl) (Tropic.Op.subRow q5 q2 q3)
               have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
               have q18 := Tropic.Op.subRow q5 q2 (Scale.R.val (Cut.dim qi1))
               have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 8 q12 19 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q5 q13 3 q2 19 rfl rfl) q18
               have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q11 _ (@Tropic.spot_intro q5 q13 6 q11 19 rfl rfl) q10 _ (@Tropic.spot_intro q5 q13 7 q10 19 rfl rfl) q9 _
                 (@Tropic.spot_intro q5 q13 5 q9 19 rfl rfl) (@Tropic.Op.subRow q5 q9 q10))) _ q19
               have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 4 _ 19 rfl rfl) q8 _ (Tropic.spot_intro q5 q13 2 q8 19 rfl rfl) q9 _ (@Tropic.spot_intro q5 q13 5 q9 19 rfl rfl)
                 (@Tropic.Op.subRow q5 q9 q8)) _ q20
               have q22 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q21)
               have q23 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q10)
               have q24 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q13 7 q10 19 rfl rfl) q23
               have q25 := Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.spot (Nat.pow 19 7)) q24
               let q28 := Tropic.Step.two q5
               have q29 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q11 _ (@Tropic.spot_intro q5 q13 6 q11 19 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 7 q10 19 rfl rfl) q9 _
                 (Tropic.spot_intro q5 q13 5 q9 19 rfl rfl) (@Tropic.Op.subRow q5 q9 q10)))
               have q30 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q5 q13 7 q10 19 rfl rfl) rfl
               have q37 := fun (q35 : Tropic.Cmp q5 (Scale.R.val p) q6 q12) => Iff.mp (@Iff.refl _) (match_dim _ x) (@Iff.mpr _ _ (@RTrop.grow G p _ _) q35)
               have q59 := fun (q1 : ¬AlmostLE (Scale.R.val p) q2 q3) => have q34 := (fun (q33 : ¬Tropic.Cmp q5 (Scale.R.val p) q6 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q38 := (Tropic.Step.cmp_link _ _ _ _
                 (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q37) :); have q40 := (fun (q27 : ¬Tropic.Cmp q5 q28 q9 q11) => have q31 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                 (Tropic.spot_intro q5 q13 6 q11 19 rfl rfl) q27 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 7)) q30 (Tropic.Pack.spot (Nat.pow 19 6)) q31 :); (Tropic.Lin.finish q5 q13 false q9 false
                 (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q5 q13 5 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0
                 (@Tropic.checked q5 q13 _ 19 rfl rfl) q38 :) :); have q42 := (fun (q26 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q9 q8)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q38
                 (Tropic.Op.maxComp q5 q8 q10 q26) :); have q43 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q42) :); have q44 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q5 q13 4 _ 19 rfl rfl) q43 :);
                 have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q38 :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 9 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q9 19 rfl rfl)
                 (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.rootMark q5 (Scale.R.val p)) :); have q51 := (fun (q45 : Tropic.Promo q5 true q11 q12) => have q47 := (Tropic.Step.cmp_link _ q28 _ _
                 (Tropic.Step.promo_cmp _ _ _ _ q45) q46 :); have q49 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ q28 q9 _ (Tropic.spot_intro q5 q13 5 q9 19 rfl rfl) q11 _
                 (Tropic.spot_intro q5 q13 6 q11 19 rfl rfl) (Classical.byContradiction q40) q38 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q13 _ q28 q11 _ (Tropic.spot_intro q5 q13 6 q11 19 rfl rfl) q12 _
                 (Tropic.spot_intro q5 q13 8 q12 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q45) q46 (@Tropic.Mag.twoMark q5 _))) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 8 q12 19 rfl rfl) _ _
                 (Tropic.spot_intro q5 q13 9 q6 19 rfl rfl) q37 q47 _ q49 (@Tropic.checked q5 q13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                 (Tropic.spot_intro q5 q13 8 q12 19 rfl rfl) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q52 :); have q57 := (fun
                 (q54 : Tropic.Good q5 true true q11) => have q55 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q5 q8 q10) q54 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q38 q55 :) :);
                 (Tropic.Lin.finish q5 q13 true q11 true (Tropic.Pack.spot (Nat.pow 19 6)) (@Tropic.spot_intro _ _ 6 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                    (Tropic.Pack.spot (Nat.pow 19 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot
                    (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))) (Tropic.Pack.spot (Nat.pow 19 7)))
                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q53) 0 (@Tropic.checked q5 q13 _ 19 rfl rfl) q57 :)
               exact Classical.byContradiction q59)

variable {X Y : E.Ray} {U V : D.Ray}

theorem pair (x : g.cable.Wire X U) (y : g.cable.Wire Y V) :
    U.pair V =ₐ[p] X.pair Y := by
  obtain ⟨r,n,m,a,b⟩ := x.box
  obtain ⟨s,l,k,c,d⟩ := y.box
  let R : Reel p := ⟨r,n,m⟩
  let S : Reel p := ⟨s,l,k⟩
  have sh := R.short
  have sh' := S.short
  rw [R.pair a,R.pair b]
  (suffices q0 : ∀ (i : NSA.Obj.El (Reel.Edge R)), AlmostEq p (Ray.pair (Ray.bend U (Reel.spin G (Reel.mark R i))) V) (Ray.pair (Ray.bend X (Reel.spin G (Reel.mark R i))) Y) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Reel.Edge R)) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C D) U q1 :); have q5 := (Plot.app (@Reel.legal_spin G q1) (Plot.app
        (@Reel.legal_mark G p R q1) q3) :); have q6 := (Plot.app (Plot.app (@Ray.legal_bend G κ C D q1) q4) q5 :); have q7 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C D) V q1 :); (Plot.app (Plot.app (@Ray.legal_pair G κ C D q1) q6) q7 :)
      have q10 := @legal_fun (NSA.Obj.El (Reel.Edge R)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Reel.Edge R)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
        Ray.pair (Ray.bend U (Reel.spin G (Reel.mark R i))) V) q9
      have q11 := @Reel.instSmallEdge G p R
      have q12 := @Scale.small_hFinite _ _ q11
      have q13 := @testable_sub _ (HFinset.pred (HFinset.univ (Reel.Edge R))) (@Scale.Small.testable _ _ q11)
      have q14 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q13
      have q15 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q11)
      have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Reel.Edge R)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Reel.Edge R)))) (fun i => Ray.pair (Ray.bend U (Reel.spin G (Reel.mark R i))) V) q10
      have q25 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El (Reel.Edge R)) (q19 : Plot q18) => have q20 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) X q17 :); have q21 := (Plot.app (@Reel.legal_spin G q17) (Plot.app
        (@Reel.legal_mark G p R q17) q19) :); have q22 := (Plot.app (Plot.app (@Ray.legal_bend G κ C E q17) q20) q21 :); have q23 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Y q17 :);
        (Plot.app (Plot.app (@Ray.legal_pair G κ C E q17) q22) q23 :)
      have q26 := @legal_fun (NSA.Obj.El (Reel.Edge R)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Reel.Edge R)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
        Ray.pair (Ray.bend X (Reel.spin G (Reel.mark R i))) Y) q25
      have q27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Reel.Edge R)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Reel.Edge R)))) (fun i => Ray.pair (Ray.bend X (Reel.spin G (Reel.mark R i))) Y) q26
      have q28 := @instSupportCount (Reel.Edge R) (HFinset.univ (Reel.Edge R))
      have q29 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ q28
      have q30 := @Scale.instIsStrictOrderedRingR G
      have q31 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q12 q15
      have q32 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q12 (@Scale.Small.testable _ _ q11) q15
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay Scale.sum false p) _ _ _ _ q16 q27 sh q0)); intro i
  rw [Ray.pair_comm _ V,Ray.pair_comm _ Y,S.pair c,S.pair d]
  (suffices q0 : ∀ (i_1 : NSA.Obj.El (Reel.Edge S)), AlmostEq p (Ray.pair (Ray.bend V (Reel.spin G (Reel.mark S i_1))) (Ray.bend U (Reel.spin G (Reel.mark R i)))) (Ray.pair (Ray.bend Y (Reel.spin G (Reel.mark S i_1))) (Ray.bend X
     (Reel.spin G (Reel.mark R i)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Reel.Edge S)) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C D) V q1 :); have q5 := (Plot.app (@Reel.legal_spin G q1) (Plot.app
        (@Reel.legal_mark G p S q1) q3) :); have q6 := (Plot.app (Plot.app (@Ray.legal_bend G κ C D q1) q4) q5 :); have q7 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C D) (Ray.bend U (Reel.spin G (Reel.mark R i))) q1 :);
        (Plot.app (Plot.app (@Ray.legal_pair G κ C D q1) q6) q7 :)
      have q10 := @legal_fun (NSA.Obj.El (Reel.Edge S)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Reel.Edge S)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 =>
        Ray.pair (Ray.bend V (Reel.spin G (Reel.mark S i_1))) (Ray.bend U (Reel.spin G (Reel.mark R i)))) q9
      have q11 := @Reel.instSmallEdge G p S
      have q12 := @Scale.small_hFinite _ _ q11
      have q13 := @testable_sub _ (HFinset.pred (HFinset.univ (Reel.Edge S))) (@Scale.Small.testable _ _ q11)
      have q14 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q13
      have q15 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q11)
      have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Reel.Edge S)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Reel.Edge S)))) (fun i_1 => Ray.pair (Ray.bend V (Reel.spin G (Reel.mark S i_1)))
        (Ray.bend U (Reel.spin G (Reel.mark R i)))) q10
      have q25 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El (Reel.Edge S)) (q19 : Plot q18) => have q20 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Y q17 :); have q21 := (Plot.app (@Reel.legal_spin G q17) (Plot.app
        (@Reel.legal_mark G p S q17) q19) :); have q22 := (Plot.app (Plot.app (@Ray.legal_bend G κ C E q17) q20) q21 :); have q23 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) (Ray.bend X (Reel.spin G (Reel.mark R i))) q17 :);
        (Plot.app (Plot.app (@Ray.legal_pair G κ C E q17) q22) q23 :)
      have q26 := @legal_fun (NSA.Obj.El (Reel.Edge S)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Reel.Edge S)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 =>
        Ray.pair (Ray.bend Y (Reel.spin G (Reel.mark S i_1))) (Ray.bend X (Reel.spin G (Reel.mark R i)))) q25
      have q27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Reel.Edge S)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Reel.Edge S)))) (fun i_1 => Ray.pair (Ray.bend Y (Reel.spin G (Reel.mark S i_1)))
        (Ray.bend X (Reel.spin G (Reel.mark R i)))) q26
      have q28 := @instSupportCount (Reel.Edge S) (HFinset.univ (Reel.Edge S))
      have q29 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ q28
      have q30 := @Scale.instIsStrictOrderedRingR G
      have q31 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q12 q15
      have q32 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q12 (@Scale.Small.testable _ _ q11) q15
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay Scale.sum false p) _ _ _ _ q16 q27 sh' q0)); intro j
  rw [Reel.spin_pair,Reel.spin_pair]
  have x := x.cut (R.mark i)
  have y := y.cut (S.mark j)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hintCast (Reel.mark S j)
   let q3 := Ray.cut V q2
   let q4 : (Hy ℝ) := hintCast (Reel.mark R i)
   let q5 := Ray.cut U q4
   let q6 := Cut.dim (q3 ⊓ q5)
   let q7 := Cut.dim q3
   let q8 := Cut.dim q5
   let q9 := q7 + q8
   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q11 := q9 / 2
   let q12 := q6 - q11
   have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q14 := q12 + 1 / 4
   let q15 := Ray.cut Y q2
   let q16 := Ray.cut X q4
   let q17 := Cut.dim (q15 ⊓ q16)
   let q18 := Cut.dim q15
   let q19 := Cut.dim q16
   let q20 := q18 + q19
   let q21 := q20 / 2
   let q22 := q17 - q21 + 1 / 4
   have q23 := @Scale.instIsStrictOrderedRingR G
   let q24 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q23 }
   let q25 := Tropic.Step.one q24
   let q26 := q6 - q17
   have q27 := @Iff.mp _ (¬Tropic.Cmp q24 p q25 q26) (@Iff.refl _) (@match_dim G κ C E p D g _ _ (@Parse.inf G κ C E G κ C D p p _ (@parse G κ C E p D g) q15 q16 q3 q5 y x))
   let q29 := Tropic.Step.two q24
   let q30 := q14 - q22
   let q31 := Tropic.Op.inv q24 2
   have q32 := Tropic.Op.flipMul q24 q9 q31 q11 (Tropic.Op.divRow q24 q9 2)
   have q33 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q24 2)
   let q34 := q8 - q19
   let q35 := q7 - q18
   let q36 : (Tropic.Basis q24) := { base := 61, env := Tropic.fork q24 9 (Tropic.fork q24 4 (Tropic.fork q24 1 (Tropic.fork q24 0 (fun h => q26) fun h => q25) (Tropic.fork q24 2 (fun h => q30) (Tropic.fork q24 3 (fun h => q7) fun h =>
                                       q8))) (Tropic.fork q24 6 (Tropic.fork q24 5 (fun h => q9) fun h => q11) (Tropic.fork q24 7 (fun h => q12) (Tropic.fork q24 8 (fun h => q6) fun h => 1 / 4)))) (Tropic.fork q24 14 (Tropic.fork q24 11
     (Tropic.fork q24 10 (fun h => q14) fun h => q18) (Tropic.fork q24 12 (fun h => q19) (Tropic.fork q24 13 (fun h => q20) fun h => q21))) (Tropic.fork q24 16 (Tropic.fork q24 15 (fun h => q17 - q21) fun h => q17) (Tropic.fork q24 17
     (fun h => q22) (Tropic.fork q24 18 (fun h => q34) fun h => q35)))) }
   have q37 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q24 q36 6 q11 61 rfl rfl) _ _ (Tropic.spot_intro q24 q36 5 q9 61 rfl rfl) _ _ (Tropic.Op.scaleMul q24 q31 q9 q11 2 1 q32 q33)
   have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q37) _ (@Tropic.Lin.rzTimes q24 q36 _ (@Tropic.Lin.radd q24 q36 q12 _ (@Tropic.spot_intro q24 q36 7 q12 61 rfl rfl) q11 _ (Tropic.spot_intro q24 q36 6 q11 61 rfl rfl) q6 _
     (@Tropic.spot_intro q24 q36 8 q6 61 rfl rfl) (@Tropic.Op.subRow q24 q6 q11)) 2)
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q24 _ q7 _ (@Tropic.spot_intro q24 _ 3 q7 61 rfl rfl) q8 _ (@Tropic.spot_intro q24 _ 4 q8 61 rfl rfl) q9 _ (@Tropic.spot_intro q24 _ 5 q9 61 rfl rfl) rfl) _ q38
   have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q24 q36 7 q12 61 rfl rfl) _ _ (Tropic.spot_intro q24 q36 9 (1 / 4) 61 rfl rfl) _ _ (Tropic.spot_intro q24 q36 10 q14 61 rfl rfl) (@Eq.refl (Scale.R G) q14)
   have q41 := Tropic.Lin.rzNeg q24 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 7)) (Tropic.Pack.spot (Nat.pow 61 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 10)))) q40
   have q42 := Tropic.Op.flipMul q24 q20 q31 q21 (Tropic.Op.divRow q24 q20 2)
   have q43 := Tropic.Lin.rscale q24 q36 q21 (Tropic.Pack.spot (Nat.pow 61 14)) (Tropic.spot_intro q24 q36 14 q21 61 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 61 13)) (Tropic.spot_intro q24 q36 13 q20 61 rfl rfl) 2 1
     (Tropic.Op.scaleMul q24 q31 q20 q21 2 1 q42 q33)
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q24 q36 _ (@Tropic.Lin.radd q24 q36 q18 _ (@Tropic.spot_intro q24 q36 11 q18 61 rfl rfl) q19 _ (@Tropic.spot_intro q24 q36 12 q19 61 rfl rfl) q20 _
     (@Tropic.spot_intro q24 q36 13 q20 61 rfl rfl) rfl)) _ q43
   have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q41 2) _ q44
   have q46 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q24 q36 _ (@Tropic.Lin.radd q24 q36 _ _ (@Tropic.spot_intro q24 q36 15 _ 61 rfl rfl) q21 _ (Tropic.spot_intro q24 q36 14 q21 61 rfl rfl) q17 _
     (@Tropic.spot_intro q24 q36 16 q17 61 rfl rfl) (@Tropic.Op.subRow q24 q17 q21))) 2
   have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q24 q36 _ (@Tropic.Lin.radd q24 q36 _ _ (@Tropic.spot_intro q24 q36 15 _ 61 rfl rfl) _ _ (Tropic.spot_intro q24 q36 9 (1 / 4) 61 rfl rfl) q22 _
     (@Tropic.spot_intro q24 q36 17 q22 61 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzTimes q24 q36 _ (@Tropic.Lin.radd q24 q36 q30 _ (@Tropic.spot_intro q24 q36 2 q30 61 rfl rfl) q22 _ (@Tropic.spot_intro q24 q36 17 q22 61 rfl rfl) q14 _
     (Tropic.spot_intro q24 q36 10 q14 61 rfl rfl) (@Tropic.Op.subRow q24 q14 q22)) 2)
   have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q24 q36 18 q34 61 rfl rfl) _ _ (Tropic.spot_intro q24 q36 12 q19 61 rfl rfl) _ _ (Tropic.spot_intro q24 q36 4 q8 61 rfl rfl) (Tropic.Op.subRow q24 q8 q19)
   have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q24 q36 19 q35 61 rfl rfl) _ _ (Tropic.spot_intro q24 q36 11 q18 61 rfl rfl) _ _ (Tropic.spot_intro q24 q36 3 q7 61 rfl rfl) (Tropic.Op.subRow q24 q7 q18)
   have q50 := Tropic.Lin.radd q24 q36 q26 (Tropic.Pack.spot (Nat.pow 61 0)) (Tropic.spot_intro q24 q36 0 q26 61 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 61 16)) (Tropic.spot_intro q24 q36 16 q17 61 rfl rfl) q6 (Tropic.Pack.spot
     (Nat.pow 61 8)) (Tropic.spot_intro q24 q36 8 q6 61 rfl rfl) (Tropic.Op.subRow q24 q6 q17)
   have q51 := Tropic.Lin.rzNeg q24 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 0)) (Tropic.Pack.spot (Nat.pow 61 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 8)))) q50
   have q52 := Tropic.Lin.rzPlus _ _ _ q49 _ (Tropic.Lin.rzTimes _ _ _ q51 2)
   have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q46 _ q47) _ (Tropic.Lin.rzPlus _ _ _ q48 _ q52)
   have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q39 _ q45) _ q53
   have q59 := @Iff.mp _ (¬Tropic.Cmp q24 p q25 q34) (@Iff.refl _) (match_dim _ x)
   have q62 := Tropic.checked q24 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 2)))))) 61 rfl rfl
   have q66 := Tropic.Lin.ofZero _ _ false q30 _ q54
   have q79 := fun (q1 : ¬AlmostEq p q14 q22) => have q57 := (fun (q56 : ¬Tropic.Cmp q24 p q25 q30) => q1 (@Iff.mpr _ _ (@Iff.refl _) q56) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57)
     (Tropic.Step.cmp_z _ _ _ _ q27) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q24 q36 1 q25 61 rfl rfl) _ _ (Tropic.spot_intro q24 q36 2 q30 61 rfl rfl) (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q27)
     (Tropic.Mag.rootMark q24 p) :); have q64 := (fun (q55 : Tropic.Cmp q24 q29 q30 q34) => have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q24 q36 2 q30 61 rfl rfl) _ _ (Tropic.spot_intro q24 q36 18 q34 61 rfl rfl) q55 q58
     (Tropic.Mag.twoMark q24 p) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q24 q36 18 q34 61 rfl rfl) _ _ (Tropic.spot_intro q24 q36 1 q25 61 rfl rfl) q59 (Tropic.Step.cmp_link _ _ _ _ q55 q58) _
     (Tropic.Mag.plus _ _ _ _ q60 _ q61) q62 :); (Tropic.Mag.finish _ _ q63 :) :); have q65 := (Tropic.Lin.ofSmall q24 q36 false q30 true q34 (Tropic.Pack.spot (Nat.pow 61 18)) (Tropic.spot_intro q24 q36 18 q34 61 rfl rfl) q64 :);
     have q67 := (Tropic.Lin.plus _ _ _ _ _ q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 18))) q65 :); have q70 := (fun (q68 : Tropic.Cmp q24 q29 q30 q35) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q24 q36 p p q35 _
     (Tropic.spot_intro q24 q36 19 q35 61 rfl rfl) q25 _ (Tropic.spot_intro q24 q36 1 q25 61 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@match_dim G κ C E p D g q15 q3 y)) (@Tropic.Step.cmp_link q24 q29 q30 q35 q68 q58) _
     (@Tropic.Mag.plus q24 q36 p _ q60 _ (@Tropic.Mag.weak q24 q36 p q29 q30 _ (Tropic.spot_intro q24 q36 2 q30 61 rfl rfl) q35 _ (Tropic.spot_intro q24 q36 19 q35 61 rfl rfl) q68 q58 (Tropic.Mag.twoMark q24 p)))
     (@Tropic.checked q24 q36 _ 61 rfl rfl)) :); have q71 := (Tropic.Lin.ofSmall q24 q36 false q30 true q35 (Tropic.Pack.spot (Nat.pow 61 19)) (Tropic.spot_intro q24 q36 19 q35 61 rfl rfl) q70 :); have q76 := (fun
     (q28 : ¬Tropic.Cmp q24 q29 q30 q26) => have q72 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q24 q36 0 q26 61 rfl rfl) q28 :); have q73 := (Tropic.Lin.times q24 q36 false q30 (Tropic.Pack.spot
     (Nat.pow 61 0)) q72 2 :); have q74 := (Tropic.Lin.plus q24 q36 false q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 19))) q71 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 0)) 2) q73 :);
     (Tropic.Lin.finish q24 q36 false q30 false (Tropic.Pack.spot (Nat.pow 61 2)) (@Tropic.spot_intro q24 _ 2 q30 61 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 3)) (Tropic.Pack.spot (Nat.pow 61 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 61 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 5)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 7)) (Tropic.Pack.spot (Nat.pow 61 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 8)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 7)) (Tropic.Pack.spot (Nat.pow 61 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 10))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 11)) (Tropic.Pack.spot (Nat.pow 61 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 61 13))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 14)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 13)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 15)) (Tropic.Pack.spot (Nat.pow 61 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 16))))) 2) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 15)) (Tropic.Pack.spot (Nat.pow 61 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 17)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 2)) (Tropic.Pack.spot (Nat.pow 61 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 10)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 61 18)) (Tropic.Pack.spot (Nat.pow 61 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 19)) (Tropic.Pack.spot (Nat.pow 61 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 3)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 0)) (Tropic.Pack.spot (Nat.pow 61 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 61 8))))) 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 19))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 0)) 2)))
     (Tropic.Lin.plus _ _ _ _ _ q67 _ q74) 1 (@Tropic.checked q24 q36 _ 61 rfl rfl) q58 :) :); have q77 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q76) q58 :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 61 rfl rfl) q27 q77 _ (@Tropic.Mag.plus q24 q36 p _ q60 _ (@Tropic.Mag.weak q24 q36 p q29 q30 _ (Tropic.spot_intro q24 q36 2 q30 61 rfl rfl) q26 _
     (Tropic.spot_intro q24 q36 0 q26 61 rfl rfl) (Classical.byContradiction q76) q58 (Tropic.Mag.twoMark q24 p))) (@Tropic.checked q24 q36 _ 61 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :)
   exact Classical.byContradiction q79)

theorem energy (x : g.cable.Wire X U) : U.energy =ₐ[p] X.energy :=
  g.pair x x

variable (R : Reel p)

def click (X : E.Ray) (i : ℤˢ) : D.Cut :=
  if i ≤ -R.r then ⊤ else if R.r < i then ⊥ else g.showCut (X.cut i)

theorem legal_click : Legal (g.click R) := by unfold click; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ρ.1.2 ≤ ρ.2)
                                                (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_1) a_1) (legal_auto (-R.r) J_1)))
                                                (legal_auto ⊤ J_1) (plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty R.r) J_1) a_1)) (legal_auto ⊥ J_1) (Plot.app (g.legal J_1) (Plot.app (Plot.app (Ray.legal_cut J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
  (plot_id J_1)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_1) a_1)))))

theorem steps (X : E.Ray) (w) :
    Flag.StepCuts (fun i => g.click R X i w) (-R.r) R.r where
  full := by simp [click]
  empty i h := by
    have l : ¬i ≤ -R.r := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := -R.r
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              have q5 := Tropic.X.Map.strict q4 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal i R.r
                              let q6 : (Hy ℝ) := hintCast q2
                              let q7 : (Hy ℝ) := hintCast R.r
                              have q8 := Tropic.Op.aliasEq q4 q6 (-q7) (Cash.NSARules.int_neg R.r)
                              let q9 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                              have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q9
                              have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q10 rfl
                              have q12 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              let q13 := Tropic.Step.zero q4
                              have q14 := Tropic.X.NF.sub _ q13 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) _ _ (Tropic.Op.negRow q4 q7) rfl (Tropic.X.NF.atom q4 q7) q12
                              have q15 := Tropic.X.NF.scale q4 (-q7) q6 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q9) 0 1 0 0 (@Eq.refl Bool true) q8 q14 q11
                              have q16 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              let q17 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hintCast i) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                              have q18 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q17)
                              have q19 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q16 q18
                              have q20 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (hintCast i) q6) (Tropic.X.NF.atom q4 (hintCast i)) q15 q19
                              have q21 := Tropic.X.Map.weak q4 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal i q2
                              let q25 := Tropic.Op.sub q4 (hintCast i) q7
                              have q26 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q27 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                              have q28 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q16 q26 q27
                              have q30 := Tropic.Op.aliasEq q4 (hintCast 0) q13 Cash.NSARules.int_zero
                              have q31 := @Cash.Proof.mzr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                              have q32 := Tropic.X.NF.scale q4 q13 (hintCast 0) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) 0 1 0 0 rfl q30 rfl q31
                              have q33 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (hintCast 0) q7) q32 (Tropic.X.NF.atom q4 q7) q12
                              have q34 := Tropic.X.Map.weak q4 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal 0 R.r
                              have q35 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (hintCast 0) q7)) q34 (@Reel.nn G p R)
                              have q36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q10 rfl
                              have q37 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q25 _ _ _ q33 q35) q36
                              have q38 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q9 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q39 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q17)
                              have q40 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q38 q39
                              have q41 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q12 q18
                              have q42 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (hintCast i) q7) (Tropic.X.NF.atom q4 (hintCast i)) (Tropic.X.NF.atom q4 q7) q41
                              have q43 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q44 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q16 q43 q27
                              have q47 := fun (q1 : ¬¬i ≤ q2) => have q23 := (fun (q22 : ¬i ≤ q2) => q1 (Iff.mpr (Iff.refl (¬i ≤ q2)) q22) :); have q24 := (@Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (hintCast i) q6)) q21
                                (Classical.byContradiction q23) :); have q29 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q25 _ _ _ q20 q24) q28 :); have q45 := (Tropic.X.D.doneNeg _ _ _ _ _
                                (Tropic.X.D.plus _ _ _ _ _ _ q29 q37 q40) q42 q44 :); (@Iff.mp _ (¬Tropic.Good q4 true true q25) q5 h q45 :)
                              exact Classical.byContradiction q47)
    simp [click,l,h]
  anti := by
    intro i j h
    have m := g.mono (show X.cut j ≤ X.cut i from fun _ => Flag.antitone _ (by exact_mod_cast h))
    dsimp [click]
    split_ifs <;> first | exact bot_le | exact le_top | exact m w | exfalso; (first
                                                                              | (set_option backward.isDefEq.respectTransparency false in
                                                                                 rename_i qi1 qi2 _
                                                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                 have q4 := Tropic.X.Map.weak q3 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal i (-R.r)
                                                                                 let q5 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hintCast j) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                                 have q6 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                 let q7 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hintCast i) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                                 have q8 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q7)
                                                                                 have q9 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q6 q8
                                                                                 have q10 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (hintCast i) (hintCast j)) (Tropic.X.NF.atom q3 (hintCast i)) (Tropic.X.NF.atom q3
                                                                                   (hintCast j)) q9
                                                                                 have q11 := Tropic.X.Map.weak q3 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal i j
                                                                                 have q12 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (hintCast i) (hintCast j))) q11 h
                                                                                 let q13 : (Hy ℝ) := hintCast (-R.r)
                                                                                 let q14 := Tropic.Op.sub q3 (hintCast i) q13
                                                                                 have q15 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q16 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                                 have q17 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q6 q15 q16
                                                                                 have q18 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q10 q12) q17
                                                                                 let q19 : (Hy ℝ) := hintCast R.r
                                                                                 have q20 := Tropic.Op.aliasEq q3 q13 (-q19) (Cash.NSARules.int_neg R.r)
                                                                                 let q21 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                                 have q22 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q3) q21
                                                                                 have q23 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q22 rfl
                                                                                 have q24 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                 have q25 := Tropic.X.NF.sub _ (Tropic.Step.zero q3) _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) _ _ (Tropic.Op.negRow q3 q19) rfl
                                                                                   (Tropic.X.NF.atom q3 q19) q24
                                                                                 let q26 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) q21
                                                                                 have q27 := Tropic.X.NF.scale q3 (-q19) q13 q26 q26 0 1 0 0 (@Eq.refl Bool true) q20 q25 q23
                                                                                 have q28 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 let q29 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q5
                                                                                 have q30 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) q29
                                                                                 have q31 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q28 q30
                                                                                 have q32 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (hintCast j) q13) (Tropic.X.NF.atom q3 (hintCast j)) q27 q31
                                                                                 have q33 := Tropic.X.Map.weak q3 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal j (-R.r)
                                                                                 have q34 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (hintCast j) q13)) q33 qi1
                                                                                 have q35 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q36 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q28 q35 q16
                                                                                 have q37 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q32 q34) q36
                                                                                 have q38 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) q26
                                                                                 have q39 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q3) q26 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) q5) q29 (@Cash.Proof.z (Hy ℝ)
                                                                                   (Tropic.X.NF.setup q3)) q26 q35 q38
                                                                                 let q40 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) q7
                                                                                 have q41 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q3) q26 q40
                                                                                 have q42 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q3) q29 q40 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q3) q26 (@Cash.Proof.leaf (Hy ℝ)
                                                                                   (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) q5)) q26 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q3) q26 q40) q39 q41
                                                                                 have q43 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q28 q8
                                                                                 have q44 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (hintCast i) q13) (Tropic.X.NF.atom q3 (hintCast i)) q27 q43
                                                                                 have q45 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                 have q46 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q24 q45 q16
                                                                                 have q47 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q18 q37 q42) q44 q46
                                                                                 have q48 := Iff.mp (Iff.refl (¬i ≤ -R.r)) qi2 (@Iff.mpr _ (Tropic.Good q3 true true q14) q4 q47)
                                                                                 exact Classical.byContradiction (fun (q1 : ¬False) => q48))
                                                                              | (set_option backward.isDefEq.respectTransparency false in
                                                                                 rename_i qi1 _ qi2
                                                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                 have q4 := Tropic.X.Map.strict q3 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal i R.r
                                                                                 let q5 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hintCast j) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                                 have q6 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                 let q7 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hintCast i) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                                 have q8 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q7)
                                                                                 have q9 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q6 q8
                                                                                 have q10 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (hintCast i) (hintCast j)) (Tropic.X.NF.atom q3 (hintCast i)) (Tropic.X.NF.atom q3
                                                                                   (hintCast j)) q9
                                                                                 have q11 := Tropic.X.Map.weak q3 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal i j
                                                                                 have q12 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (hintCast i) (hintCast j))) q11 h
                                                                                 let q13 : (Hy ℝ) := hintCast R.r
                                                                                 let q14 := Tropic.Op.sub q3 (hintCast i) q13
                                                                                 have q15 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q16 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                                 have q17 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q6 q15 q16
                                                                                 have q18 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q10 q12) q17
                                                                                 have q21 := fun (q19 : ¬Tropic.Good q3 true true (Tropic.Op.sub q3 (hintCast j) q13)) => Iff.mp (Iff.refl (¬R.r < j)) qi1 (@Iff.mpr _ _
                                                                                   (@Tropic.X.Map.strict q3 _ _ j _) q19)
                                                                                 let q22 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                                 have q23 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                 have q24 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q5)
                                                                                 have q25 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q23 q24
                                                                                 have q26 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (hintCast j) q13) (Tropic.X.NF.atom q3 (hintCast j)) (Tropic.X.NF.atom q3 q13) q25
                                                                                 have q27 := Tropic.X.D.good _ _ q14 _ _ _ q26 (Classical.byContradiction q21)
                                                                                 have q28 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q29 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q23 q28 q16
                                                                                 have q30 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q22)
                                                                                 have q31 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q28 q30
                                                                                 have q32 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) q22) (@Cash.Proof.leaf (Hy ℝ)
                                                                                   (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) q7)
                                                                                 have q33 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q31 q32
                                                                                 have q34 := Tropic.X.D.plus _ _ _ _ _ _ q18 (Tropic.X.D.negate _ _ _ _ _ q27 q29) q33
                                                                                 have q35 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q23 q8
                                                                                 have q36 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (hintCast i) q13) (Tropic.X.NF.atom q3 (hintCast i)) (Tropic.X.NF.atom q3 q13) q35
                                                                                 have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                 have q39 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q37 q38 q16
                                                                                 have q40 := @Iff.mp _ (¬Tropic.Good q3 true true q14) q4 qi2 (Tropic.X.D.doneNeg _ _ _ _ _ q34 q36 q39)
                                                                                 exact Classical.byContradiction (fun (q1 : ¬False) => q40)))

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- Use transported cuts (with endpoints fixed to top/bottom). -/
def emit (X : E.Ray) : D.Ray where
  val w := (g.steps R X w).flag ((neg_nonpos.mpr R.nn).trans R.nn)
    (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                    let q2 : (Hy ℝ) := -hintCast R.r
                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                    let q6 := Tropic.Step.one q5
                    have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                    have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast R.r) fun h => Tropic.Step.zero q5) }) 1 q2 7 rfl rfl
                    have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast R.r) fun h => Tropic.Step.zero q5) }) 2 (hintCast R.r) 7 rfl rfl
                    have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast R.r) fun h => Tropic.Step.zero q5) }) 3
                      (Tropic.Step.zero q5) 7 rfl rfl
                    have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.negRow q5 (hintCast R.r))
                    have q14 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q13)
                    have q19 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast R.r) fun h => Tropic.Step.zero q5) }) 0 q6 7 rfl rfl
                    have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast R.r) fun h => Tropic.Step.zero q5) }) (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                    have q24 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hintCast R.r)) => have q15 := (Tropic.Lin.plus q5
                      ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast R.r) fun h => Tropic.Step.zero q5) }) false q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
                      (Tropic.Lin.ofGood _ _ false q2 true _ _ q12 rfl) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q9) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _
                      (Tropic.Lin.plus _ _ _ _ _ q14 _ q15) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17)
                      (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q19 (@Reel.mod G p R) q18 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q21 := (Tropic.Mag.plus _ _ _ _ q20 _
                      (@Tropic.Mag.weak q5 _ _ _ q2 _ q10 _ _ q11 (Classical.byContradiction q17) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
                      have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q10 q1 q8 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                    exact Classical.byContradiction q24)) R.mod (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Cut.legal_val J) (Plot.app (Plot.app (legal_click g R J) (legal_auto X J)) a)) (legal_auto w J))
  legal := by (set_option backward.isDefEq.respectTransparency false in
               have q23 := @instIsOrderedAddMonoidHy _ _ _ Int.instIsOrderedAddMonoid
               have q24 := @neg_nonpos _ _ _ (@IsOrderedAddMonoid.toAddLeftMono _ _ _ q23) R.r
               have q25 := LE.le.trans (Iff.mpr q24 (@Reel.nn G p R)) (@Reel.nn G p R)
               have q29 := @congrArg _ Prop _ _ (Scale.Mod G) (@hintCast_neg ℝ Real.instRing R.r)
               let q31 : (Hy ℝ) := -hintCast R.r
               have q33 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q34 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q33 }
               let q35 := Tropic.Step.one q34
               have q37 := fun (q32 : Tropic.Good q34 false false q35) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q32)
               have q39 := Tropic.spot_intro q34 ({ base := 7, env := Tropic.fork q34 1 (Tropic.fork q34 0 (fun h => q35) fun h => q31) (Tropic.fork q34 2 (fun h => hintCast R.r) fun h => Tropic.Step.zero q34) }) 1 q31 7 rfl rfl
               have q40 := Tropic.spot_intro q34 ({ base := 7, env := Tropic.fork q34 1 (Tropic.fork q34 0 (fun h => q35) fun h => q31) (Tropic.fork q34 2 (fun h => hintCast R.r) fun h => Tropic.Step.zero q34) }) 2 (hintCast R.r) 7 rfl rfl
               have q41 := Tropic.spot_intro q34 ({ base := 7, env := Tropic.fork q34 1 (Tropic.fork q34 0 (fun h => q35) fun h => q31) (Tropic.fork q34 2 (fun h => hintCast R.r) fun h => Tropic.Step.zero q34) }) 3
                 (Tropic.Step.zero q34) 7 rfl rfl
               have q42 := Tropic.Lin.radd _ _ _ _ q39 _ _ q40 _ _ q41 (Tropic.Op.negRow q34 (hintCast R.r))
               have q43 := Tropic.Lin.ofZero _ _ false q31 _ (Tropic.Lin.rzNeg _ _ _ q42)
               have q48 := Tropic.spot_intro q34 ({ base := 7, env := Tropic.fork q34 1 (Tropic.fork q34 0 (fun h => q35) fun h => q31) (Tropic.fork q34 2 (fun h => hintCast R.r) fun h => Tropic.Step.zero q34) }) 0 q35 7 rfl rfl
               have q51 := Tropic.checked q34 ({ base := 7, env := Tropic.fork q34 1 (Tropic.fork q34 0 (fun h => q35) fun h => q31) (Tropic.fork q34 2 (fun h => hintCast R.r) fun h => Tropic.Step.zero q34) }) (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
               have q53 := fun (q30 : ¬Scale.Mod G q31) => have q46 := (fun (q38 : ¬Tropic.Cmp q34 (Tropic.Step.two q34) q31 (hintCast R.r)) => have q44 := (Tropic.Lin.plus q34
                 ({ base := 7, env := Tropic.fork q34 1 (Tropic.fork q34 0 (fun h => q35) fun h => q31) (Tropic.fork q34 2 (fun h => hintCast R.r) fun h => Tropic.Step.zero q34) }) false q31 (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ false q31 true _ _ q41 rfl) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q40 q38) :); (Tropic.Lin.finish _ _ _ _ true _
                 (@Tropic.spot_intro q34 _ 1 q31 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q43 _ q44) 0 (@Tropic.checked q34 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q34 (Scale.v G) q31 q35 q30) :) :); have q47 := (Tropic.Step.cmp_link _ _ _ _
                 (Classical.byContradiction q46) (Tropic.Step.cmp_z q34 (Scale.v G) q31 q35 q30) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ q48 (@Reel.mod G p R) q47 (Tropic.Mag.rootMark q34 (Scale.v G)) :);
                 have q50 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.weak q34 _ _ _ q31 _ q39 _ _ q40 (Classical.byContradiction q46) (Tropic.Step.cmp_z q34 (Scale.v G) q31 q35 q30) (@Tropic.Mag.twoMark q34 _)) :);
                 have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q39 q30 q37 _ q50 q51 :); (Tropic.Mag.finish _ _ q52 :)
               have q75 := @steps G κ C E p D g R X
               have q76 := Eq.mpr (id q29) (Classical.byContradiction q53)
               have q77 := @Reel.mod G p R
               have q90 := fun (q78 : NSA.Obj.El D.Ω) (q79 : Probe) => have q88 := (fun (q80 : Probe) (q81 : NSA.Obj.El (Arr q80.obj q79.obj)) (q82 : NSA.Obj.El q80.obj → NSA.Obj.El (fixed ℤ)) (q83 : Plot q82) =>
                 have q84 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) X q80 :); have q85 := (Plot.app (Plot.app (@legal_click G κ C E p D g R q80) q84) q83 :); have q86 := (@legal_auto _ _ _ (NSA.instAllLegalEl D.Ω) q78 q80 :);
                 (Plot.app (Plot.app (@Cut.legal_val G κ C D q80) q85) q86 :) :); (@plot_fun q79 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Obj.Sub (D.V q78)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn (fixed ℤ))
                                                                                     (fun i x => Sub.instLawZoneSpace) (fun i i_1 => (click g R X i_1).val q78) q88 :)
               exact fun (q1 : Probe) => have q74 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El D.Ω) (q5 : Plot q4) => have q6 := (Plot.app (@Flag.StepCuts.legal_flag G κ C q2) (Plot.app
                 (@legal_V G κ C D q2) q5) :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℤ)) (-R.r) q2 :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℤ)) R.r q2 :); have q17 := (fun (q9 : Probe)
                 (q10 : NSA.Obj.El (Arr q9.obj q2.obj)) (q11 : NSA.Obj.El q9.obj → NSA.Obj.El (fixed ℤ)) (q12 : Plot q11) => have q13 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) X q9 :); have q14 := (Plot.app (Plot.app
                 (@legal_click G κ C E p D g R q9) q13) q12 :); have q15 := (Plot.app (@legal_ieval_const q9.obj q2.obj q10 q9) (plot_id q9) :); (Plot.app (Plot.app (@Cut.legal_val G κ C D q9) q14) (Plot.app (Plot.asLegal q5 q9) q15) :) :);
                 have q18 := (@plot_fun q2 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Obj.Sub (D.V (q4 i))) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => Sub.instLawZoneSpace) (fun i i_1 =>
                 (click g R X i_1).val (q4 i)) q17 :); have q20 := (fun (q19 : NSA.Obj.El q2.obj) => @steps G κ C E p D g R X (q4 q19) :); have q21 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (Plot.app q6 q7) q8) q18) q20
                 (@plot_proof q2 _ q20) :); have q26 := (plot_proof (fun (q22 : NSA.Obj.El q2.obj) => q25) :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ q21 (fun (q22 : NSA.Obj.El q2.obj) => q25) q26 :); have q54 := (fun
                 (q28 : NSA.Obj.El q2.obj) => Eq.mpr (id q29) (Classical.byContradiction q53) :); have q55 := (@Plot.app _ _ _ _ _ _ _ _ q27 q54 (plot_proof q54) :); have q57 := (plot_proof (fun (q56 : NSA.Obj.El q2.obj) =>
                 @Reel.mod G p R) :); have q58 := (@Plot.app _ _ _ _ _ _ _ _ q55 (fun (q56 : NSA.Obj.El q2.obj) => @Reel.mod G p R) q57 :); have q72 := (fun (q59 : NSA.Obj.El q2.obj) => fun (q60 : Probe) => have q69 := (fun (q61 : Probe)
                 (q62 : NSA.Obj.El (Arr q61.obj q60.obj)) (q63 : NSA.Obj.El q61.obj → NSA.Obj.El (fixed ℤ)) (q64 : Plot q63) => have q65 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) X q61 :); have q66 := (Plot.app (Plot.app
                 (@legal_click G κ C E p D g R q61) q65) q64 :); have q67 := (@legal_auto _ _ _ (NSA.instAllLegalEl D.Ω) (q4 q59) q61 :); (Plot.app (Plot.app (@Cut.legal_val G κ C D q61) q66) q67 :) :); (@plot_fun q60 (fun i => NSA.Obj.El
                 (fixed ℤ)) (fun i x => Obj.Sub (D.V (q4 q59))) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => (click g R X i_1).val (q4 q59)) q69 :) :);
                 (@Plot.app _ _ _ _ _ _ _ _ q58 q72 (@plot_proof q2 _ q72) :) :); (@plot_fun q1 (fun i => NSA.Obj.El D.Ω) (fun i x => Obj.Flag (D.V x)) (internalSpace Dyn) (Flag.space C) (fun i => instLawElInternalSpaceDyn D.Ω) (fun i x =>
                                                                                     Flag.instLawSpace) (fun i w => Flag.StepCuts.flag (q75 w) q25 q76 q77 (q90 w)) q74 :))

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_emit : Legal (g.emit R) := by unfold emit; (set_option backward.isDefEq.respectTransparency false in
                                                                   let q6 := internalSpace Dyn
                                                                   let q24 := C.zoneSpace
                                                                   have q31 := @instIsOrderedAddMonoidHy _ _ _ Int.instIsOrderedAddMonoid
                                                                   have q32 := @neg_nonpos _ _ _ (@IsOrderedAddMonoid.toAddLeftMono _ _ _ q31) R.r
                                                                   have q33 := LE.le.trans (Iff.mpr q32 (@Reel.nn G p R)) (@Reel.nn G p R)
                                                                   have q37 := @congrArg _ Prop _ _ (Scale.Mod G) (@hintCast_neg ℝ Real.instRing R.r)
                                                                   let q39 : (Hy ℝ) := -hintCast R.r
                                                                   have q41 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q42 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q41 }
                                                                   let q43 := Tropic.Step.one q42
                                                                   have q45 := fun (q40 : Tropic.Good q42 false false q43) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q40)
                                                                   have q47 := Tropic.spot_intro q42 ({ base := 7, env := Tropic.fork q42 1 (Tropic.fork q42 0 (fun h => q43) fun h => q39) (Tropic.fork q42 2 (fun h => hintCast R.r) fun h =>
                                                                     Tropic.Step.zero q42) }) 1 q39 7 rfl rfl
                                                                   have q48 := Tropic.spot_intro q42 ({ base := 7, env := Tropic.fork q42 1 (Tropic.fork q42 0 (fun h => q43) fun h => q39) (Tropic.fork q42 2 (fun h => hintCast R.r) fun h =>
                                                                     Tropic.Step.zero q42) }) 2 (hintCast R.r) 7 rfl rfl
                                                                   have q49 := Tropic.spot_intro q42 ({ base := 7, env := Tropic.fork q42 1 (Tropic.fork q42 0 (fun h => q43) fun h => q39) (Tropic.fork q42 2 (fun h => hintCast R.r) fun h =>
                                                                     Tropic.Step.zero q42) }) 3 (Tropic.Step.zero q42) 7 rfl rfl
                                                                   have q50 := Tropic.Lin.radd _ _ _ _ q47 _ _ q48 _ _ q49 (Tropic.Op.negRow q42 (hintCast R.r))
                                                                   have q51 := Tropic.Lin.ofZero _ _ false q39 _ (Tropic.Lin.rzNeg _ _ _ q50)
                                                                   have q56 := Tropic.spot_intro q42 ({ base := 7, env := Tropic.fork q42 1 (Tropic.fork q42 0 (fun h => q43) fun h => q39) (Tropic.fork q42 2 (fun h => hintCast R.r) fun h =>
                                                                     Tropic.Step.zero q42) }) 0 q43 7 rfl rfl
                                                                   have q59 := Tropic.checked q42 ({ base := 7, env := Tropic.fork q42 1 (Tropic.fork q42 0 (fun h => q43) fun h => q39) (Tropic.fork q42 2 (fun h => hintCast R.r) fun h =>
                                                                     Tropic.Step.zero q42) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                   have q61 := fun (q38 : ¬Scale.Mod G q39) => have q54 := (fun (q46 : ¬Tropic.Cmp q42 (Tropic.Step.two q42) q39 (hintCast R.r)) => have q52 := (Tropic.Lin.plus q42
                                                                     ({ base := 7, env := Tropic.fork q42 1 (Tropic.fork q42 0 (fun h => q43) fun h => q39) (Tropic.fork q42 2 (fun h => hintCast R.r) fun h =>
                                                                     Tropic.Step.zero q42) }) false q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ false q39 true _ _ q49 rfl) (Tropic.Pack.spot (Nat.pow 7 2))
                                                                     (Tropic.Lin.ofSmall _ _ false _ false _ _ q48 q46) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q42 _ 1 q39 7 rfl rfl) _
                                                                     (Tropic.Lin.plus _ _ _ _ _ q51 _ q52) 0 (@Tropic.checked q42 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q42 (Scale.v G) q39 q43 q38) :) :);
                                                                     have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) (Tropic.Step.cmp_z q42 (Scale.v G) q39 q43 q38) :);
                                                                     have q57 := (Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ q56 (@Reel.mod G p R) q55 (Tropic.Mag.rootMark q42 (Scale.v G)) :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _
                                                                     (@Tropic.Mag.weak q42 _ _ _ q39 _ q47 _ _ q48 (Classical.byContradiction q54) (Tropic.Step.cmp_z q42 (Scale.v G) q39 q43 q38) (@Tropic.Mag.twoMark q42 _)) :);
                                                                     have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q56 _ _ q47 q38 q45 _ q58 q59 :); (Tropic.Mag.finish _ _ q60 :)
                                                                   have q83 := @steps G κ C E p D g R
                                                                   have q84 := Eq.mpr (id q37) (Classical.byContradiction q61)
                                                                   have q85 := @Reel.mod G p R
                                                                   have q99 := fun (q86 : Ray E) (q87 : NSA.Obj.El D.Ω) (q88 : Probe) => have q97 := (fun (q89 : Probe) (q90 : NSA.Obj.El (Arr q89.obj q88.obj))
                                                                     (q91 : NSA.Obj.El q89.obj → NSA.Obj.El (fixed ℤ)) (q92 : Plot q91) => have q93 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) q86 q89 :); have q94 := (Plot.app
                                                                     (Plot.app (@legal_click G κ C E p D g R q89) q93) q92 :); have q95 := (@legal_auto _ _ _ (NSA.instAllLegalEl D.Ω) q87 q89 :); (Plot.app (Plot.app
                                                                     (@Cut.legal_val G κ C D q89) q94) q95 :) :); (@plot_fun q88 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Obj.Sub (D.V q87)) q6 q24 (fun i => instLawElInternalSpaceDyn
                                                                                                                     (fixed ℤ)) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => (click g R q86 i_1).val q87) q97 :)
                                                                   have q233 := fun (q169 : Ray E) (q170 : Probe) => have q217 := (fun (q171 : Probe) (q172 : NSA.Obj.El (Arr q171.obj q170.obj)) (q173 : NSA.Obj.El q171.obj → NSA.Obj.El D.Ω)
                                                                     (q174 : Plot q173) => have q175 := (Plot.app (@Flag.StepCuts.legal_flag G κ C q171) (Plot.app (@legal_V G κ C D q171) q174) :); have q176 := (@legal_auto _ _ _
                                                                     (NSA.instAllLegalEl (fixed ℤ)) (-R.r) q171 :); have q177 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℤ)) R.r q171 :); have q187 := (fun (q178 : Probe)
                                                                     (q179 : NSA.Obj.El (Arr q178.obj q171.obj)) (q180 : NSA.Obj.El q178.obj → NSA.Obj.El (fixed ℤ)) (q181 : Plot q180) => have q182 := (@legal_auto _ _ _
                                                                     (@Ray.instAllLegal G κ C E) q169 q178 :); have q183 := (Plot.app (@legal_click G κ C E p D g R q178) q182 :); have q184 := (Plot.app (@Cut.legal_val G κ C D q178)
                                                                     (Plot.app q183 q181) :); have q185 := (Plot.app (@legal_ieval_const q178.obj q171.obj q179 q178) (plot_id q178) :); (Plot.app q184 (Plot.app
                                                                     (Plot.asLegal q174 q178) q185) :) :); have q188 := (@plot_fun q171 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Obj.Sub (D.V (q173 i))) q6 q24 (fun i =>
                                                                     instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => (click g R q169 i_1).val (q173 i)) q187 :); have q189 := (Plot.app (Plot.app
                                                                     (Plot.app q175 q176) q177) q188 :); have q191 := (fun (q190 : NSA.Obj.El q171.obj) => @steps G κ C E p D g R q169 (q173 q190) :);
                                                                     have q192 := (@Plot.app _ _ _ _ _ _ _ _ q189 q191 (@plot_proof q171 _ q191) :); have q194 := (plot_proof (fun (q193 : NSA.Obj.El q171.obj) => q33) :);
                                                                     have q195 := (@Plot.app _ _ _ _ _ _ _ _ q192 (fun (q193 : NSA.Obj.El q171.obj) => q33) q194 :); have q197 := (plot_proof (fun (q196 : NSA.Obj.El q171.obj) => q84) :);
                                                                     have q198 := (@Plot.app _ _ _ _ _ _ _ _ q195 (fun (q196 : NSA.Obj.El q171.obj) => q84) q197 :); have q200 := (plot_proof (fun (q199 : NSA.Obj.El q171.obj) => q85) :);
                                                                     have q201 := (@Plot.app _ _ _ _ _ _ _ _ q198 (fun (q199 : NSA.Obj.El q171.obj) => q85) q200 :); have q215 := (fun (q202 : NSA.Obj.El q171.obj) => fun (q203 : Probe) =>
                                                                     have q212 := (fun (q204 : Probe) (q205 : NSA.Obj.El (Arr q204.obj q203.obj)) (q206 : NSA.Obj.El q204.obj → NSA.Obj.El (fixed ℤ)) (q207 : Plot q206) =>
                                                                     have q208 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) q169 q204 :); have q209 := (Plot.app (@legal_click G κ C E p D g R q204) q208 :); have q210 := (Plot.app
                                                                     (@Cut.legal_val G κ C D q204) (Plot.app q209 q207) :); have q211 := (@legal_auto _ _ _ (NSA.instAllLegalEl D.Ω) (q173 q202) q204 :); (Plot.app q210 q211 :) :);
                                                                     (@plot_fun q203 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Obj.Sub (D.V (q173 q202))) q6 q24 (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x =>
                                                                     Sub.instLawZoneSpace) (fun i i_1 => (click g R q169 i_1).val (q173 q202)) q212 :) :); (@Plot.app _ _ _ _ _ _ _ _ q201 q215 (@plot_proof q171 _ q215) :) :);
                                                                     have q218 := (@steps G κ C E p D g R q169 :); have q231 := (fun (q219 : NSA.Obj.El D.Ω) (q220 : Probe) => have q229 := (fun (q221 : Probe) (q222 : NSA.Obj.El
                                                                     (Arr q221.obj q220.obj)) (q223 : NSA.Obj.El q221.obj → NSA.Obj.El (fixed ℤ)) (q224 : Plot q223) => have q225 := (@legal_auto _ _ _
                                                                     (@Ray.instAllLegal G κ C E) q169 q221 :); have q226 := (Plot.app (@legal_click G κ C E p D g R q221) q225 :); have q227 := (Plot.app (@Cut.legal_val G κ C D q221)
                                                                     (Plot.app q226 q224) :); have q228 := (@legal_auto _ _ _ (NSA.instAllLegalEl D.Ω) q219 q221 :); (Plot.app q227 q228 :) :); (@plot_fun q220 (fun i => NSA.Obj.El (fixed ℤ))
                                                                     (fun i x => Obj.Sub (D.V q219)) q6 q24 (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => Sub.instLawZoneSpace) (fun i i_1 =>
                                                                     (click g R q169 i_1).val q219) q229 :) :); (@plot_fun q170 (fun i => NSA.Obj.El D.Ω) (fun i x => Obj.Flag (D.V x)) q6 (Flag.space C) (fun i =>
                                                                                                                   instLawElInternalSpaceDyn D.Ω) (fun i x => Flag.instLawSpace) (fun i w => Flag.StepCuts.flag (q218 w) q33 q84 q85
                                                                                                                   (q231 w)) q217 :)
                                                                   exact fun (q1 : Probe) => have q168 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Ray E) (q5 : Plot q4) => have q82 := (fun
                                                                     (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El D.Ω) (q10 : Plot q9) => have q11 := (Plot.app (@Flag.StepCuts.legal_flag G κ C q7)
                                                                     (Plot.app (@legal_V G κ C D q7) q10) :); have q12 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℤ)) (-R.r) q7 :); have q13 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                     (fixed ℤ)) R.r q7 :); have q23 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q7.obj)) (q16 : NSA.Obj.El q14.obj → NSA.Obj.El (fixed ℤ)) (q17 : Plot q16) =>
                                                                     have q18 := (Plot.app (@legal_ieval_const q14.obj q7.obj q15 q14) (plot_id q14) :); have q19 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q14) q18 :);
                                                                     have q20 := (Plot.app (@legal_click G κ C E p D g R q14) (Plot.app (Plot.asLegal q5 q14) q19) :); have q21 := (Plot.app (@Cut.legal_val G κ C D q14) (Plot.app q20 q17) :);
                                                                     (Plot.app q21 (Plot.app (Plot.asLegal q10 q14) q18) :) :); have q25 := (@plot_fun q7 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Obj.Sub (D.V (q9 i))) q6 q24 (fun i =>
                                                                     instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => (click g R (q4 (ieval q8 i)) i_1).val (q9 i)) q23 :); have q28 := (fun
                                                                     (q26 : NSA.Obj.El q7.obj) => @steps G κ C E p D g R (q4 (ieval q8 q26)) (q9 q26) :); have q29 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app
                                                                     (Plot.app q11 q12) q13) q25) q28 (@plot_proof q7 _ q28) :); have q34 := (plot_proof (fun (q30 : NSA.Obj.El q7.obj) => q33) :); have q35 := (@Plot.app _ _ _ _ _ _ _ _ q29
                                                                     (fun (q30 : NSA.Obj.El q7.obj) => q33) q34 :); have q62 := (fun (q36 : NSA.Obj.El q7.obj) => Eq.mpr (id q37) (Classical.byContradiction q61) :);
                                                                     have q63 := (@Plot.app _ _ _ _ _ _ _ _ q35 q62 (plot_proof q62) :); have q65 := (plot_proof (fun (q64 : NSA.Obj.El q7.obj) => @Reel.mod G p R) :);
                                                                     have q66 := (@Plot.app _ _ _ _ _ _ _ _ q63 (fun (q64 : NSA.Obj.El q7.obj) => @Reel.mod G p R) q65 :); have q80 := (fun (q67 : NSA.Obj.El q7.obj) => fun (q68 : Probe) =>
                                                                     have q77 := (fun (q69 : Probe) (q70 : NSA.Obj.El (Arr q69.obj q68.obj)) (q71 : NSA.Obj.El q69.obj → NSA.Obj.El (fixed ℤ)) (q72 : Plot q71) =>
                                                                     have q73 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) (q4 (ieval q8 q67)) q69 :); have q74 := (Plot.app (Plot.app (@legal_click G κ C E p D g R q69) q73) q72 :);
                                                                     have q75 := (@legal_auto _ _ _ (NSA.instAllLegalEl D.Ω) (q9 q67) q69 :); (Plot.app (Plot.app (@Cut.legal_val G κ C D q69) q74) q75 :) :); (@plot_fun q68 (fun i =>
                                                                     NSA.Obj.El (fixed ℤ)) (fun i x => Obj.Sub (D.V (q9 q67))) q6 q24 (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => (click g R
                                                                     (q4 (ieval q8 q67)) i_1).val (q9 q67)) q77 :) :); (@Plot.app _ _ _ _ _ _ _ _ q66 q80 (@plot_proof q7 _ q80) :) :); have q100 := (@plot_fun q2 (fun i => NSA.Obj.El D.Ω)
                                                                     (fun i x => Obj.Flag (D.V x)) q6 (Flag.space C) (fun i => instLawElInternalSpaceDyn D.Ω) (fun i x => Flag.instLawSpace) (fun i w => Flag.StepCuts.flag (q83
                                                                     (q4 i) w) q33 q84 q85 (q99 (q4 i) w)) q82 :); have q166 := (fun (q101 : NSA.Obj.El q2.obj) => have q150 := (@steps G κ C E p D g R (q4 q101) :); have q163 := (fun
                                                                     (q151 : NSA.Obj.El D.Ω) (q152 : Probe) => have q161 := (fun (q153 : Probe) (q154 : NSA.Obj.El (Arr q153.obj q152.obj)) (q155 : NSA.Obj.El q153.obj → NSA.Obj.El (fixed ℤ))
                                                                     (q156 : Plot q155) => have q157 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) (q4 q101) q153 :); have q158 := (Plot.app (@legal_click G κ C E p D g R q153) q157 :);
                                                                     have q159 := (Plot.app (@Cut.legal_val G κ C D q153) (Plot.app q158 q156) :); have q160 := (@legal_auto _ _ _ (NSA.instAllLegalEl D.Ω) q151 q153 :);
                                                                     (Plot.app q159 q160 :) :); (@plot_fun q152 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Obj.Sub (D.V q151)) q6 q24 (fun i => instLawElInternalSpaceDyn (fixed ℤ))
                                                                     (fun i x => Sub.instLawZoneSpace) (fun i i_1 => (click g R (q4 q101) i_1).val q151) q161 :) :); (fun (q102 : Probe) => have q149 := (fun (q103 : Probe) (q104 : NSA.Obj.El
                                                                     (Arr q103.obj q102.obj)) (q105 : NSA.Obj.El q103.obj → NSA.Obj.El D.Ω) (q106 : Plot q105) => have q107 := (Plot.app (@Flag.StepCuts.legal_flag G κ C q103) (Plot.app
                                                                     (@legal_V G κ C D q103) q106) :); have q108 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℤ)) (-R.r) q103 :); have q109 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                     (fixed ℤ)) R.r q103 :); have q119 := (fun (q110 : Probe) (q111 : NSA.Obj.El (Arr q110.obj q103.obj)) (q112 : NSA.Obj.El q110.obj → NSA.Obj.El (fixed ℤ))
                                                                     (q113 : Plot q112) => have q114 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) (q4 q101) q110 :); have q115 := (Plot.app (@legal_click G κ C E p D g R q110) q114 :);
                                                                     have q116 := (Plot.app (@Cut.legal_val G κ C D q110) (Plot.app q115 q113) :); have q117 := (Plot.app (@legal_ieval_const q110.obj q103.obj q111 q110) (plot_id q110) :);
                                                                     (Plot.app q116 (Plot.app (Plot.asLegal q106 q110) q117) :) :); have q120 := (@plot_fun q103 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Obj.Sub (D.V (q105 i))) q6 q24
                                                                     (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => (click g R (q4 q101) i_1).val (q105 i)) q119 :); have q121 := (Plot.app
                                                                     (Plot.app (Plot.app q107 q108) q109) q120 :); have q123 := (fun (q122 : NSA.Obj.El q103.obj) => @steps G κ C E p D g R (q4 q101) (q105 q122) :);
                                                                     have q124 := (@Plot.app _ _ _ _ _ _ _ _ q121 q123 (@plot_proof q103 _ q123) :); have q126 := (plot_proof (fun (q125 : NSA.Obj.El q103.obj) => q33) :);
                                                                     have q127 := (@Plot.app _ _ _ _ _ _ _ _ q124 (fun (q125 : NSA.Obj.El q103.obj) => q33) q126 :); have q129 := (plot_proof (fun (q128 : NSA.Obj.El q103.obj) => q84) :);
                                                                     have q130 := (@Plot.app _ _ _ _ _ _ _ _ q127 (fun (q128 : NSA.Obj.El q103.obj) => q84) q129 :); have q132 := (plot_proof (fun (q131 : NSA.Obj.El q103.obj) => q85) :);
                                                                     have q133 := (@Plot.app _ _ _ _ _ _ _ _ q130 (fun (q131 : NSA.Obj.El q103.obj) => q85) q132 :); have q147 := (fun (q134 : NSA.Obj.El q103.obj) => fun (q135 : Probe) =>
                                                                     have q144 := (fun (q136 : Probe) (q137 : NSA.Obj.El (Arr q136.obj q135.obj)) (q138 : NSA.Obj.El q136.obj → NSA.Obj.El (fixed ℤ)) (q139 : Plot q138) =>
                                                                     have q140 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) (q4 q101) q136 :); have q141 := (Plot.app (@legal_click G κ C E p D g R q136) q140 :); have q142 := (Plot.app
                                                                     (@Cut.legal_val G κ C D q136) (Plot.app q141 q139) :); have q143 := (@legal_auto _ _ _ (NSA.instAllLegalEl D.Ω) (q105 q134) q136 :); (Plot.app q142 q143 :) :);
                                                                     (@plot_fun q135 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Obj.Sub (D.V (q105 q134))) q6 q24 (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x =>
                                                                     Sub.instLawZoneSpace) (fun i i_1 => (click g R (q4 q101) i_1).val (q105 q134)) q144 :) :); (@Plot.app _ _ _ _ _ _ _ _ q133 q147 (@plot_proof q103 _ q147) :) :);
                                                                     (@plot_fun q102 (fun i => NSA.Obj.El D.Ω) (fun i x => Obj.Flag (D.V x)) q6 (Flag.space C) (fun i => instLawElInternalSpaceDyn D.Ω) (fun i x => Flag.instLawSpace)
                                                                     (fun i w => Flag.StepCuts.flag (q150 w) q33 q84 q85 (q163 w)) q149 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Ray.legal_mk G κ C D q2) q100) q166
                                                                     (@plot_proof q2 _ q166) :) :); (@plot_fun q1 (fun i => Ray E) (fun i x => Ray D) (Space.hom q6 (Flag.space C)) (Space.hom q6 (Flag.space C)) (fun i =>
                                                                                                       Ray.instLawHomInternalSpaceDynSpace) (fun i x => Ray.instLawHomInternalSpaceDynSpace) (fun i X =>
                                                                                                       { val := fun w => Flag.StepCuts.flag (q83 X w) q33 q84 q85 (q99 X w), legal := q233 X }) q168 :))

theorem zbox (X) : (g.emit R X).ZBox R.r := by intro; dsimp [emit]; exact Flag.StepCuts.zOn _

theorem wire (x : X.ZBox R.r) : g.cable.Wire X (g.emit R X) := by
  refine ⟨x.whole R.nn R.tame,(g.zbox R X).whole R.nn R.tame, fun i => ?_⟩
  rw [show (g.emit R X).cut ↑i = g.click R X i by
    (suffices q0 : ∀ (w : NSA.Obj.El D.Ω), ((emit g R X).val w).cut (hintCast i) = (click g R X i).val w from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @id (∀ (w : NSA.Obj.El D.Ω), (Ray.cut (emit g R X) (hintCast i)).val w = (click g R X i).val w) q0
        exact Cut.pilot_eq _ _ q1)); intro; dsimp [emit]; rw [Flag.StepCuts.cut_int]]
  unfold click; split
  · rw [show X.cut ↑i = ⊤ by (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), (X.val w).cut (hintCast i) = ⊤ from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have q1 := @id (∀ (w : NSA.Obj.El E.Ω), (Ray.cut X (hintCast i)).val w = Cut.val ⊤ w) q0
                                 exact Cut.pilot_eq _ _ q1)); exact fun w => (x w).steps.below ‹_›]
    exact g.cable.top
  split
  · rw [show X.cut ↑i = ⊥ by (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), (X.val w).cut (hintCast i) = ⊥ from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have q1 := @id (∀ (w : NSA.Obj.El E.Ω), (Ray.cut X (hintCast i)).val w = Cut.val ⊥ w) q0
                                 exact Cut.pilot_eq _ _ q1)); exact fun w => (x w).steps.empty i ‹_›]
    exact g.cable.bot
  · rfl

end Glass
end OAI.NumberTheory.RankCircuits.XTR.Lab
