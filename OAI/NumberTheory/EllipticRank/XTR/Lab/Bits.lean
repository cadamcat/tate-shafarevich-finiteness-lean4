-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Reel
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Wall

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

variable {p : G.R} {X X' Y Y' Z W : E.Ray}

section Cut
variable {a b c : E.Cut}

theorem wall_compl_dim (h : IsCompl (wall p a) (wall p b)) :
    a.dim + b.dim =ₐ[p] 1 := by
  have i := h.inf_eq_bot; have s := h.sup_eq_top
  rw [← wall_inf,wall_eq_bot] at i
  rw [← wall_sup,wall_eq_top] at s
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Cut.dim a + Cut.dim b
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Tropic.Step.two q5
   let q7 := q2 - 1
   let q8 := Cut.dim (a ⊔ b) - 1
   let q9 := Tropic.Step.one q5
   let q10 := Cut.dim (a ⊓ b)
   let q11 := q10 - 0
   let q12 := Tropic.Step.zero q5
   let q13 := q10 + Cut.dim (a ⊔ b)
   let q14 := Tropic.Op.sub q5 q13 q2
   let q15 : (Tropic.Basis q5) := { base := 21, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => q2) fun h => q11))) (Tropic.fork q5 6
     (Tropic.fork q5 5 (fun h => q12) fun h => q10) (Tropic.fork q5 7 (fun h => Cut.dim (a ⊔ b)) (Tropic.fork q5 8 (fun h => q13) fun h => q14))) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 2 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q9 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q2 21 rfl rfl) (Tropic.Op.subRow q5 q2 q9)
   have q17 := Tropic.Lin.radd q5 q15 q11 (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q5 q15 4 q11 21 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro q5 q15 5 q12 21 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 21 6))
     (Tropic.spot_intro q5 q15 6 q10 21 rfl rfl) (Tropic.Op.subRow q5 q10 q12)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
   have q19 := Tropic.spot_intro q5 q15 7 (Cut.dim (a ⊔ b)) 21 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q9 21 rfl rfl) _ _ q19 (Tropic.Op.subRow q5 (Cut.dim (a ⊔ b)) q9)
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 6 q10 21 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q5 q15 8 q13 21 rfl rfl) rfl
   have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q14 _ (@Tropic.spot_intro q5 q15 9 q14 21 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 3 q2 21 rfl rfl) q13 _
     (Tropic.spot_intro q5 q15 8 q13 21 rfl rfl) (@Tropic.Op.subRow q5 q13 q2)))
   have q23 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
   have q24 := Tropic.Lin.ofGood _ _ false q7 true _ _ (Tropic.spot_intro q5 q15 5 q12 21 rfl rfl) rfl
   have q25 := Tropic.Lin.ofZero _ _ false q7 _ q23
   have q26 := Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q24
   have q30 := @Iff.mp _ (¬Tropic.Cmp q5 p q9 q8) (@Iff.refl _) s
   have q36 := @Iff.mp _ (Tropic.Good q5 false false q14) (Tropic.Op.eqSub q5 q13 q2) (@Cut.valuation G κ C E a b)
   have q37 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q15 9 q14 21 rfl rfl) q36
   have q45 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q47 := fun (q1 : ¬AlmostEq p q2 1) => have q29 := (fun (q28 : ¬Tropic.Cmp q5 p q9 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29)
     (Tropic.Step.cmp_z _ _ _ _ q30) :); have q33 := (fun (q27 : Tropic.Cmp q5 q6 q7 q11) => have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 4 q11 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q9 21 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) i) (Tropic.Step.cmp_link _ _ _ _ q27 q31) _ (@Tropic.Mag.plus q5 q15 p _ (@Tropic.Mag.weak q5 q15 p p q9 _ (Tropic.spot_intro q5 q15 1 q9 21 rfl rfl) q7 _ (Tropic.spot_intro q5 q15 2 q7 21 rfl rfl)
     (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) (@Tropic.Mag.rootMark q5 p)) _ (@Tropic.Mag.weak q5 q15 p q6 q7 _ (Tropic.spot_intro q5 q15 2 q7 21 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 4 q11 21 rfl rfl) q27 q31
     (@Tropic.Mag.twoMark q5 p))) (@Tropic.checked q5 q15 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :) :); have q34 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 4 q11 21 rfl rfl) q33 :); have q41 := (fun
     (q3 : ¬Tropic.Cmp q5 q6 q7 q8) => have q35 := (Tropic.Lin.ofSmall q5 q15 false q7 true q8 (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q5 q15 0 q8 21 rfl rfl) q3 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 0))) q35 (Tropic.Pack.spot (Nat.pow 21 9)) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q34 _ q38 :); (Tropic.Lin.finish q5 q15 false q7 true
     (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q5 _ 2 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9))
     (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.spot (Nat.pow 21 9))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q39) 0 (@Tropic.checked q5 q15 _ 21 rfl rfl) q31 :) :); have q42 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q41) q31 :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q9 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q7 21 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30)
     (Tropic.Mag.rootMark q5 p) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 q8 21 rfl rfl) (Classical.byContradiction q41) q31 (Tropic.Mag.twoMark q5 p) :);
     have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q9 21 rfl rfl) q30 q42 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) q45 :); (Tropic.Mag.finish _ _ q46 :)
   exact Classical.byContradiction q47)

/-- c covered by its parts in a and b. -/
def Ports {L : Type*} [Lattice L] (c a b : L) := c ≤ (c ⊓ a) ⊔ (c ⊓ b)

theorem ports_iff (h : Disjoint (wall p a) (wall p b)) :
    Ports (wall p c) (wall p a) (wall p b) ↔
      (c ⊓ a).dim + (c ⊓ b).dim =ₐ[p] c.dim := by
  have i : ((c ⊓ a) ⊓ (c ⊓ b)).dim =ₐ[p] 0 :=
    wall_eq_bot.mp (by
      apply bot_unique
      exact h (wall_mono p (inf_le_left.trans inf_le_right))
        (wall_mono p (inf_le_right.trans inf_le_right)))
  have l := (c ⊓ a).valuation (c ⊓ b)
  rw [Ports, ← wall_inf, ← wall_inf, ← wall_sup]
  have u : wall p (c ⊓ a ⊔ c ⊓ b) ≤ wall p c :=
    wall_mono _ (sup_le inf_le_left inf_le_left)
  constructor
  · intro g; (set_option backward.isDefEq.respectTransparency false in
              let q2 := Cut.dim (c ⊓ a) + Cut.dim (c ⊓ b)
              have q4 := @Scale.instIsStrictOrderedRingR G
              let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
              let q6 := Tropic.Step.two q5
              let q7 := q2 - Cut.dim c
              let q8 := Cut.dim (c ⊓ a ⊔ c ⊓ b) - Cut.dim c
              let q9 := Tropic.Step.one q5
              let q10 := Cut.dim (c ⊓ a ⊓ (c ⊓ b))
              let q11 := q10 - 0
              let q12 := Tropic.Step.zero q5
              let q13 := Tropic.Op.sub q5 (q10 + Cut.dim (c ⊓ a ⊔ c ⊓ b)) q2
              let q14 : (Tropic.Basis q5) := { base := 21, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q9) (Tropic.fork q5 2 (fun h => q7) (Tropic.fork q5 3 (fun h => Cut.dim c) fun h => q2)))
                                                 (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q11) (Tropic.fork q5 6 (fun h => q12) fun h => q10)) (Tropic.fork q5 8 (fun h => Cut.dim (c ⊓ a ⊔ c ⊓ b)) (Tropic.fork q5 9 (fun h =>
                q10 + Cut.dim (c ⊓ a ⊔ c ⊓ b)) fun h => q13))) }
              have q15 := Tropic.spot_intro q5 q14 3 (Cut.dim c) 21 rfl rfl
              have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 2 q7 21 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q5 q14 4 q2 21 rfl rfl) (Tropic.Op.subRow q5 q2 (Cut.dim c))
              have q17 := Tropic.Lin.radd q5 q14 q11 (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro q5 q14 5 q11 21 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.spot_intro q5 q14 6 q12 21 rfl rfl) q10 (Tropic.Pack.spot
                (Nat.pow 21 7)) (Tropic.spot_intro q5 q14 7 q10 21 rfl rfl) (Tropic.Op.subRow q5 q10 q12)
              have q18 := Tropic.Lin.rzNeg q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) q17
              have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q14 q13 _ (@Tropic.spot_intro q5 q14 10 q13 21 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 4 q2 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 9 _ 21 rfl rfl)
                (@Tropic.Op.subRow q5 _ q2)) _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q8 _ (@Tropic.spot_intro q5 q14 0 q8 21 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q5 q14 8 _ 21 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
              have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q10 _ (Tropic.spot_intro q5 q14 7 q10 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 8 _ 21 rfl rfl) _ _
                (@Tropic.spot_intro q5 q14 9 _ 21 rfl rfl) rfl)) _ q19
              have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q16 _ q18) _ q20
              have q22 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q14 6 q12 21 rfl rfl) rfl
              have q23 := Tropic.Lin.ofZero _ _ false q7 _ q21
              have q24 := Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.spot (Nat.pow 21 6)) q22
              have q28 := @Iff.mp _ (¬Tropic.Cmp q5 p q9 q8) (@Iff.refl _) (wall_dim (le_antisymm u g))
              have q33 := @Iff.mp _ (Tropic.Good q5 false false q13) (@Tropic.Op.eqSub q5 _ q2) l
              have q34 := Tropic.Lin.ofGood _ _ false q7 true _ _ (Tropic.spot_intro q5 q14 10 q13 21 rfl rfl) q33
              have q43 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
              have q45 := fun (q1 : ¬AlmostEq p q2 (Cut.dim c)) => have q27 := (fun (q26 : ¬Tropic.Cmp q5 p q9 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27)
                (Tropic.Step.cmp_z _ _ _ _ q28) :); have q31 := (fun (q25 : Tropic.Cmp q5 q6 q7 q11) => have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 5 q11 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q9 21 rfl rfl)
                (@Iff.mp _ _ (@Iff.refl _) i) (Tropic.Step.cmp_link _ _ _ _ q25 q29) _ (@Tropic.Mag.plus q5 q14 p _ (@Tropic.Mag.weak q5 q14 p p q9 _ (Tropic.spot_intro q5 q14 1 q9 21 rfl rfl) q7 _ (Tropic.spot_intro q5 q14 2 q7 21 rfl rfl)
                (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q28) (@Tropic.Mag.rootMark q5 p)) _ (@Tropic.Mag.weak q5 q14 p q6 q7 _ (Tropic.spot_intro q5 q14 2 q7 21 rfl rfl) q11 _
                (Tropic.spot_intro q5 q14 5 q11 21 rfl rfl) q25 q29 (@Tropic.Mag.twoMark q5 p))) (@Tropic.checked q5 q14 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                (Tropic.spot_intro q5 q14 5 q11 21 rfl rfl) q31 :); have q39 := (fun (q3 : ¬Tropic.Cmp q5 q6 q7 q8) => have q35 := (Tropic.Lin.ofSmall q5 q14 false q7 false q8 (Tropic.Pack.spot (Nat.pow 21 0))
                (Tropic.spot_intro q5 q14 0 q8 21 rfl rfl) q3 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q34 (Tropic.Pack.spot (Nat.pow 21 0)) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _
                (Tropic.Pack.spot (Nat.pow 21 5)) q32 _ q36 :); (Tropic.Lin.finish q5 q14 false q7 false (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q5 _ 2 q7 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10))
                (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 3)))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))))) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))
                (Tropic.Pack.spot (Nat.pow 21 0))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q37) 0 (@Tropic.checked q5 q14 _ 21 rfl rfl) q29 :) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q29 :);
                have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q9 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q7 21 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q28)
                (Tropic.Mag.rootMark q5 p) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 2 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q8 21 rfl rfl) (Classical.byContradiction q39) q29
                (Tropic.Mag.twoMark q5 p) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q9 21 rfl rfl) q28 q40 _ (Tropic.Mag.plus _ _ _ _ q41 _ q42) q43 :);
                (Tropic.Mag.finish _ _ q44 :)
              exact Classical.byContradiction q45)
  · intro g; exact (wall_eq_of_dim u (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := Cut.dim (c ⊓ a ⊔ c ⊓ b)
                                          have q4 := @Scale.instIsStrictOrderedRingR G
                                          let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                                          let q6 := Cut.dim c - q2
                                          let q7 := max q6 0
                                          let q8 := Tropic.Step.zero q5
                                          let q9 := Tropic.Op.sub q5 q7 q8
                                          let q10 := Cut.dim (c ⊓ a ⊓ (c ⊓ b)) - 0
                                          let q11 := Tropic.Step.one q5
                                          let q12 := Tropic.Op.sub q5 q7 q6
                                          let q13 : (Tropic.Basis q5) := { base := 27, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q11) fun h => q7)) (Tropic.fork q5 4
                                                                             (Tropic.fork q5 3 (fun h => q9) fun h => q6) (Tropic.fork q5 5 (fun h => q2) fun h => Cut.dim c))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q12)
                                            (Tropic.fork q5 8 (fun h => q8) fun h => Cut.dim (c ⊓ a) + Cut.dim (c ⊓ b) - Cut.dim c)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Cut.dim (c ⊓ a) + Cut.dim (c ⊓ b)) fun h => Cut.dim
                                            (c ⊓ a ⊓ (c ⊓ b))) (Tropic.fork q5 12 (fun h => Cut.dim (c ⊓ a ⊓ (c ⊓ b)) + q2) fun h => Tropic.Op.sub q5 (Cut.dim (c ⊓ a ⊓ (c ⊓ b)) + q2) (Cut.dim (c ⊓ a) + Cut.dim (c ⊓ b))))) }
                                          have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 7 q12 27 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q6 27 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q7 27 rfl rfl)
                                            (Tropic.Op.subRow q5 q7 q6)
                                          have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 3 q9 27 rfl rfl) _ _ (Tropic.spot_intro q5 q13 8 q8 27 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q7 27 rfl rfl)
                                            (Tropic.Op.subRow q5 q7 q8)
                                          have q16 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                          have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 4 q6 27 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 5 q2 27 rfl rfl) _ _
                                            (@Tropic.spot_intro q5 _ 6 _ 27 rfl rfl) (@Tropic.Op.subRow q5 _ q2))) _ q16
                                          have q18 := Tropic.spot_intro q5 q13 11 (Cut.dim (c ⊓ a ⊓ (c ⊓ b))) 27 rfl rfl
                                          have q19 := Tropic.Op.subRow q5 (Cut.dim (c ⊓ a ⊓ (c ⊓ b))) q8
                                          have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q5 q13 8 q8 27 rfl rfl) _ _ q18 q19
                                          have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 9 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 6 _ 27 rfl rfl) _ _
                                            (@Tropic.spot_intro q5 q13 10 _ 27 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ q20
                                          have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ q18 q2 _ (@Tropic.spot_intro q5 q13 5 q2 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 12 _ 27 rfl rfl) rfl) _
                                            (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 13 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 12 _ 27 rfl rfl)
                                            (@Tropic.Op.subRow q5 _ _)))
                                          have q23 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
                                          let q26 := Tropic.Step.two q5
                                          have q29 := @Iff.mp _ (¬Tropic.Cmp q5 p q11 q10) (@Iff.refl _) i
                                          have q31 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q13 8 q8 27 rfl rfl) rfl
                                          have q35 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.times
                                            (Tropic.Pack.spot (Nat.pow 27 2)) 1))) 27 rfl rfl
                                          have q50 := Tropic.spot_intro q5 q13 13 (Tropic.Op.sub q5 (Cut.dim (c ⊓ a ⊓ (c ⊓ b)) + q2) (Cut.dim (c ⊓ a) + Cut.dim (c ⊓ b))) 27 rfl rfl
                                          have q51 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _) l)
                                          have q63 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
                                          have q65 := fun (q1 : ¬AlmostLE p (Cut.dim c) q2) => have q28 := (fun (q27 : ¬Tropic.Cmp q5 p q11 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q30 := (Tropic.Step.cmp_link _ _ _ _
                                            (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29) :); have q37 := (fun (q25 : ¬Tropic.Cmp q5 q26 q7 q9) => have q32 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                            (Tropic.spot_intro q5 q13 3 q9 27 rfl rfl) q25 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) q31 (Tropic.Pack.spot (Nat.pow 27 3)) q32 :);
                                            have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q15)) _ q33 :); (Tropic.Lin.finish q5 q13 false q7 false (Tropic.Pack.spot (Nat.pow 27 2))
                                            (Tropic.spot_intro q5 q13 2 q7 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) q34 0 q35 q30 :) :); have q39 := (fun
                                            (q24 : ¬Tropic.Good q5 false false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q30 (Tropic.Op.maxComp q5 q6 q8 q24) :); have q40 := (Tropic.Step.of_zero _ _ true
                                            (Classical.byContradiction q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q13 7 q12 27 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _
                                            (Tropic.Lin.ofZero _ _ true q9 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q41 :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q11 27 rfl rfl) _ _
                                            (Tropic.spot_intro q5 q13 2 q7 27 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.rootMark q5 p) :); have q47 := (fun (q43 : Tropic.Promo q5 false q9 (Cut.dim
                                            (c ⊓ a) + Cut.dim (c ⊓ b) - Cut.dim c)) => have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.plus q5 q13 p _ (@Tropic.Mag.weak q5 q13 p q26 q7 _
                                            (Tropic.spot_intro q5 q13 2 q7 27 rfl rfl) q9 _ (Tropic.spot_intro q5 q13 3 q9 27 rfl rfl) (Classical.byContradiction q37) q30 (@Tropic.Mag.twoMark q5 p)) _ (@Tropic.Mag.weak q5 q13 p q26 q9 _
                                            (Tropic.spot_intro q5 q13 3 q9 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 9 _ 27 rfl rfl) (@Tropic.Step.promo_cmp q5 q9 _ _ q43) (@Tropic.Step.cmp_link q5 q26 q7 q9
                                            (Classical.byContradiction q37) q30) (@Tropic.Mag.twoMark q5 p))) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q13 9 _ 27 rfl rfl) _ _
                                            (Tropic.spot_intro q5 q13 1 q11 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) g) (@Tropic.Step.cmp_link q5 q26 q9 _ (@Tropic.Step.promo_cmp q5 q9 _ _ q43) (@Tropic.Step.cmp_link q5 q26 q7 q9
                                            (Classical.byContradiction q37) q30)) _ q45 (@Tropic.checked q5 q13 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :) :); have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                            (@Tropic.spot_intro q5 q13 9 _ 27 rfl rfl) q47 :); have q57 := (fun (q54 : Tropic.Good q5 true true q9) => have q55 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q5 q6 q8) q54 :);
                                            (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q30 q55 :) :); have q59 := (fun (q3 : ¬Tropic.Promo q5 true q9 q10) => have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                            (Tropic.spot_intro q5 q13 0 q10 27 rfl rfl) q3 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q49 (Tropic.Pack.spot (Nat.pow 27 13))
                                            (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q50 q51) :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q48 _ q52 :); (Tropic.Lin.finish q5 q13 true q9 true (Tropic.Pack.spot
                                            (Nat.pow 27 3)) (@Tropic.spot_intro q5 _ 3 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
                                            (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                                            (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                                            (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot
                                            (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9))
                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.spot (Nat.pow 27 13))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q53) 0
                                            (@Tropic.checked q5 q13 _ 27 rfl rfl) q57 :) :); have q60 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59) :); have q61 := (Tropic.Step.cmp_link _ _ _ _
                                            (Classical.byContradiction q37) q30 :); have q62 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.plus q5 q13 p _ (@Tropic.Mag.weak q5 q13 p q26 q7 _ (Tropic.spot_intro q5 q13 2 q7 27 rfl rfl) q9 _
                                            (Tropic.spot_intro q5 q13 3 q9 27 rfl rfl) (Classical.byContradiction q37) q30 (@Tropic.Mag.twoMark q5 p)) _ (@Tropic.Mag.weak q5 q13 p q26 q9 _ (Tropic.spot_intro q5 q13 3 q9 27 rfl rfl) q10 _
                                            (Tropic.spot_intro q5 q13 0 q10 27 rfl rfl) q60 q61 (@Tropic.Mag.twoMark q5 p))) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q10 27 rfl rfl) _ _
                                            (Tropic.spot_intro q5 q13 1 q11 27 rfl rfl) q29 (Tropic.Step.cmp_link _ q26 _ _ q60 q61) _ q62 q63 :); (Tropic.Mag.finish _ _ q64 :)
                                          exact Classical.byContradiction q65))).ge

end Cut
namespace Ray

def high (p : G.R) (X : E.Ray) (i : ℤˢ) := wall p (X.cut i)

def OppBits (p : G.R) (X X' : E.Ray) :=
  ∀ i, IsCompl (X.high p i) (X'.high p (1-i))

def SplitBits (p : G.R) (Z X X' : E.Ray) :=
  ∀ j i, Ports (Z.high p j) (X.high p i) (X'.high p (1-i))

set_option maxHeartbeats 4000000 in
theorem Opp.bits (o : Opp p X X') (x : X.Integral) (x' : X'.Integral) :
    OppBits p X X' := by
  intro i
  have q :
      (X.cut i ⊓ X'.cut (1-i:ℤˢ)).dim +
        (1 - (X.cut i ⊔ X'.cut (1-i:ℤˢ)).dim) ≤
      (X + X').energy := by
    (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Sub.dim ((X.val w).cut (hintCast i) ⊓ (X'.val w).cut (hintCast (1 - i))) + (dim (E.V w) - Sub.dim ((X.val w).cut (hintCast i) ⊔ (X'.val w).cut (hintCast (1 - i)))) ≤ Flag.pair (X.val w + X'.val w)
       (X.val w + X'.val w) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @id (∀ (w : NSA.Obj.El E.Ω), Sub.dim ((cut X (hintCast i) ⊓ cut X' (hintCast (1 - i))).val w) + (dim (E.V w) - Sub.dim ((cut X (hintCast i) ⊔ cut X' (hintCast (1 - i))).val w)) ≤ Flag.pair ((X + X').val w)
          ((X + X').val w)) q0
        exact Stat.le (@Stat.add G κ C E _ _ _ _ (@Cut.stat_dim G κ C E _) (@Stat.sub G κ C E _ _ _ _ (@stat_one G κ C E) (@Cut.stat_dim G κ C E _))) (@stat_energy G κ C E (X + X')) q1)); intro w
    (suffices q0 : ∀ (x13 : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x13) → (Scale.Mod G y) → (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x13)) x13) → (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor y)) y) → @LE.le
       (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x13) (@LE.le (NSA.Obj.El (fixed ℝ)) _
       (hintCast (1 - i)) y)) (@Classical.propDecidable (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x13) (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (1 - i)) y))) 1 0) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
       (NSA.Obj.El (fixed ℝ)) _ 1 (@ite (NSA.Obj.El (fixed ℝ)) (@Or (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x13) (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (1 - i)) y)) (@Classical.propDecidable (@Or (@LE.le (NSA.Obj.El (fixed ℝ)) _
       (hintCast i) x13) (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (1 - i)) y))) 1 0))) ((x13 + y) * (x13 + y)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q1 := stageOf (X.val w) (X'.val w)
        have q2 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X'.val w) q1
        have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (X'.val w) q1
        have q4 := Stage.Mark.inf (Stage.Eval.cut q2 (hintCast i)) (Stage.Eval.cut q3 (hintCast (1 - i)))
        have q5 := Stage.Val.add (Stage.Mark.dim q4) (@Stage.Val.sub G κ C _ _ _ q1 _ _ _ _ (@Stage.dim G κ C _ _ _ q1) (@Stage.Mark.dim G κ C _ _ _ q1 _ _ (@Stage.Mark.sup G κ C _ _ _ q1 _ _ _ _ (Stage.Eval.cut q2 (hintCast i))
          (Stage.Eval.cut q3 (hintCast (1 - i))))))
        have q6 := Stage.Eval.pair (Stage.Eval.add q2 q3) (Stage.Eval.add q2 q3)
        have q7 := Stage.usingHyp _ (Stage.le q5 q6) (Stage.Two.hyp (stage_integral q3)) (x' w)
        have q8 := Stage.usingHyp _ q7 (Stage.Two.hyp (stage_integral q2)) (x w)
        exact Stage.finish _ q8 q0))
    intro a b _ _ ha hb
    rw [← ha,← hb]; split_ifs <;> (first
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 _
                                      let q2 : (NSA.Obj.El (fixed ℝ)) := 1 + (1 - 1)
                                      let q3 : (Hy ℝ) := hintCast (hfloor a)
                                      let q4 : (Hy ℝ) := hintCast (hfloor b)
                                      let q5 := q3 + q4
                                      let q6 := q5 * q5
                                      have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                      have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q11 := Tropic.Step.one q9
                                      have q13 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      have q14 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q13 rfl
                                      let q15 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      have q16 := Tropic.X.NF.scale q9 q11 2 q15 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) 0 2 1 0 rfl (Tropic.Op.castRow q9 2)
                                        (Tropic.X.NF.one q9) q14
                                      have q19 := fun (q7 : ¬Tropic.Cmp q9 (Tropic.Step.two q9) 2 q11) => have q12 := (Tropic.X.D.small _ false _ false q11 _ (Tropic.X.NF.one q9) q7 :); have q17 := (Tropic.X.D.donePos _ _ _ _
                                        (Tropic.X.D.scale _ _ _ _ _ _ _ _ q12 q14) q16 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q9 2) (Tropic.Step.of_zero _ _ true q17) :)
                                      have q22 := fun (q20 : Tropic.Good q9 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q9 2) (Tropic.Step.of_zero _ _ true q20)
                                      have q25 := fun (q23 : ¬Tropic.Good q9 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q9 2) (Tropic.Step.sign_cover _ _ q23)
                                      have q26 := Tropic.X.D.good _ _ q11 _ _ _ q16 (Classical.byContradiction q25)
                                      have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                      have q28 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q26 q27) (Tropic.X.NF.one q9)
                                      have q30 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q15
                                      have q31 := Tropic.X.NF.sub _ _ _ (1 - 1) _ _ _ (Tropic.Op.subRow q9 q11 q11) (Tropic.X.NF.one q9) (Tropic.X.NF.one q9) q30
                                      have q32 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q15
                                      have q33 := Tropic.X.NF.add _ q11 _ q2 _ _ _ rfl (Tropic.X.NF.one q9) q31 q32
                                      have q34 := @Cash.Proof.preB _ (Tropic.X.NF.setup q9) q4 _ _ _ 1 1 q13
                                      have q35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                      let q36 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      have q37 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q9) q36
                                      have q38 := @Cash.Proof.preR _ (Tropic.X.NF.setup q9) q3 _ _ _ 1 q37
                                      have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                                      let q40 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q4 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      let q41 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q40
                                      let q42 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q3 1 q36
                                      let q43 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q42
                                      have q44 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q41 q43
                                      have q45 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q35 q39 q44
                                      have q46 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q36
                                      have q47 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q3 _ _ _ 1 q46
                                      have q48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                                      have q49 := @Cash.Proof.preB _ (Tropic.X.NF.setup q9) q3 _ _ _ 1 1 q13
                                      have q50 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                      let q51 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q3 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      let q52 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q51
                                      have q53 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q43 q52
                                      have q54 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q48 q50 q53
                                      have q55 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q41 q52
                                      have q56 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q42 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q57 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q41 q52
                                      let q58 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) q42
                                      have q59 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q57 q58
                                      have q60 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q55 q56 q59
                                      have q61 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q45 q54 q60
                                      let q62 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      let q63 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q62
                                      let q64 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q36
                                      have q65 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q63 q64
                                      let q66 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q64 q63
                                      have q67 := Tropic.X.NF.add q9 q3 q4 q5 q63 q64 q66 (@Eq.refl (Hy ℝ) q5) (Tropic.X.NF.atom q9 q3) (Tropic.X.NF.atom q9 q4) q65
                                      let q68 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q57 q58
                                      have q69 := Tropic.X.NF.mul q9 q5 q5 q6 q66 q66 q68 (@Eq.refl (Hy ℝ) q6) q67 q67 q61
                                      have q70 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q42 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q72 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q73 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q72 q32
                                      have q74 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q73 q71 q32
                                      have q75 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q74 q70 q32
                                      let q76 := Tropic.Op.sub q9 q2 q6
                                      let q77 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q40
                                      let q78 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q15 q77
                                      let q79 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q51
                                      let q80 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q78 q79
                                      let q81 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 2, 0⟩) q42
                                      have q82 := Tropic.X.NF.sub q9 q2 q6 q76 q15 q68 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q80 q81) (Tropic.Op.subRow q9 q2 q6) q33 q69 q75
                                      have q83 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q77 q15
                                      have q84 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q78 q79
                                      have q85 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q9) q77 q79 q15 q78 q80 q83 q84
                                      have q86 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q80 q81
                                      have q87 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q77 q79) q81 q15 q80 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q80 q81) q85 q86
                                      have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q76 q11) q82 (Tropic.X.NF.one q9) q87
                                      have q89 := Tropic.X.G.sub _ _ q11 q11 (1 - 1) (Tropic.X.G.one q9 XRTrop.discrete) (Tropic.X.G.one q9 XRTrop.discrete) (Tropic.Op.subRow q9 q11 q11)
                                      have q90 := Tropic.X.G.add _ _ q11 _ _ (Tropic.X.G.one q9 XRTrop.discrete) q89 (@Eq.refl (Hy ℝ) q2)
                                      have q91 := Tropic.X.G.add _ _ _ _ _ (XRTrop.hInt (hfloor a)) (XRTrop.hInt (hfloor b)) rfl
                                      have q92 := Tropic.X.G.sub _ _ _ _ _ q90 (Tropic.X.G.mul _ _ _ _ _ q91 q91 rfl) (Tropic.Op.subRow q9 q2 q6)
                                      have q97 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
                                      have q98 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q72 q71 q97
                                      have q99 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q77 q79) q81 q57 q58 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ)
                                        (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q98 q70 q97
                                      have q104 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q106 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q104 q105 q97
                                      let q108 : (Hy ℝ) := hintCast i
                                      have q109 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q110 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q108 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      have q111 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q110)
                                      have q112 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q109 q111
                                      have q113 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q108 q3) (Tropic.X.NF.atom q9 q108) (Tropic.X.NF.atom q9 q3) q112
                                      have q114 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q108 q3)) (Tropic.Op.leSub q9 q108 q3) (@And.left _ _ qi1)
                                      have q115 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q116 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q115 q109 q97
                                      have q117 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q113 q114) q116
                                      let q118 : (Hy ℝ) := hintCast (1 - i)
                                      let q119 : (Hy ℝ) := hintCast 1
                                      have q120 := Tropic.Op.aliasEq q9 q118 (q119 - q108) (Cash.NSARules.int_sub 1 i)
                                      have q121 := Tropic.Op.aliasEq q9 q119 q11 Cash.NSARules.int_one
                                      have q122 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                      have q123 := Tropic.X.NF.scale q9 q11 q119 q15 q15 0 1 0 0 rfl q121 (Tropic.X.NF.one q9) q122
                                      have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q125 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q124 q32
                                      have q126 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q119 q108) q123 (Tropic.X.NF.atom q9 q108) q125
                                      have q127 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q110
                                      have q128 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q127 rfl
                                      let q129 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q110
                                      have q130 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q15 q129
                                      have q131 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q122 q128 q130
                                      let q132 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q15 q129
                                      have q133 := Tropic.X.NF.scale q9 (q119 - q108) q118 q132 q132 0 1 0 0 (@Eq.refl Bool true) q120 q126 q131
                                      have q134 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q135 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q134 q32
                                      have q136 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q135 q130
                                      have q137 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q118 q4) q133 (Tropic.X.NF.atom q9 q4) q136
                                      have q138 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q118 q4)) (Tropic.Op.leSub q9 q118 q4) (@And.right _ _ qi1)
                                      have q139 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q140 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q139 q134 q97
                                      have q141 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q140 q124 q97
                                      have q142 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q137 q138) q141
                                      have q143 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q63
                                      have q144 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q9) q129 q63 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q110) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q63 q124 q143
                                      have q145 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ)
                                        (Tropic.X.NF.setup q9))) q64) q63
                                      have q146 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q144 q145
                                      have q147 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
                                      have q148 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q134 q147
                                      have q149 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q148 q109 q147
                                      have q151 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q154 := fun (q1 : ¬q2 ≤ q6) => have q95 := (fun (q93 : Tropic.Good q9 true true q76) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q2 q6) q93) :); have q96 := (Tropic.X.Gap.pos _ _
                                        (Tropic.X.G.gap _ _ _ q92 rfl) q95 :); have q100 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.good _ true q6 false _ _ q88 q96) q69 q99 :); have q101 := (Tropic.Step.sign_zero _ _
                                        (Tropic.Step.square q9 q5 q6 rfl) q100 :); have q102 := (fun (q29 : ¬Tropic.Good q9 false false q5) => Tropic.Step.prod_nz q9 q5 q5 q6 rfl q29 q29 q101 :); have q103 := (Tropic.Step.of_zero q9 q5 true
                                        (Classical.byContradiction q102) :); have q107 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ q66 q67 q103) q106 :); have q150 := (Tropic.X.D.plus _ _ _ _ _ _ q107
                                        (Tropic.X.D.plus _ _ _ _ _ _ q117 q142 q146) q149 :); have q152 := (Tropic.X.D.doneNeg _ _ _ _ _ q150 (Tropic.X.NF.one q9) q151 :);
                                        (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 (Tropic.Step.sign_zero _ _ q28 q152) :)
                                      exact Classical.byContradiction q154)
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 qi2
                                      have q2 := Iff.mp (@Iff.refl _) qi2 (@Or.inl _ _ (@And.left _ _ qi1))
                                      have q3 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (1 + (1 - 0)) ((hintCast (hfloor a) + hintCast (hfloor b)) * (hintCast (hfloor a) + hintCast (hfloor b))))) => q2
                                      exact Classical.byContradiction q3)
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : (NSA.Obj.El (fixed ℝ)) := 0 + (1 - 1)
                                      let q3 : (Hy ℝ) := hintCast (hfloor a)
                                      let q4 : (Hy ℝ) := hintCast (hfloor b)
                                      let q5 := q3 + q4
                                      let q6 := q5 * q5
                                      have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                      let q10 := Tropic.Op.sub q9 q2 q6
                                      have q11 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      have q12 := @Cash.Proof.preB _ (Tropic.X.NF.setup q9) q4 _ _ _ 1 1 q11
                                      have q13 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                                      let q14 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      have q15 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q9) q14
                                      have q16 := @Cash.Proof.preR _ (Tropic.X.NF.setup q9) q3 _ _ _ 1 q15
                                      have q17 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                      let q18 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q4 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      let q19 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q18
                                      let q20 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q3 1 q14
                                      let q21 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q20
                                      have q22 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q19 q21
                                      have q23 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q13 q17 q22
                                      have q24 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q14
                                      have q25 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q3 _ _ _ 1 q24
                                      have q26 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                      have q27 := @Cash.Proof.preB _ (Tropic.X.NF.setup q9) q3 _ _ _ 1 1 q11
                                      have q28 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                      let q29 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q3 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      let q30 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q29
                                      have q31 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q21 q30
                                      have q32 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q26 q28 q31
                                      have q33 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q19 q30
                                      have q34 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q20 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q35 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q19 q30
                                      let q36 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) q20
                                      have q37 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q35 q36
                                      have q38 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q33 q34 q37
                                      have q39 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q23 q32 q38
                                      let q40 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
                                      let q41 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q14
                                      have q42 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q40 q41
                                      let q43 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q41 q40
                                      have q44 := Tropic.X.NF.add q9 q3 q4 q5 q40 q41 q43 (@Eq.refl (Hy ℝ) q5) (Tropic.X.NF.atom q9 q3) (Tropic.X.NF.atom q9 q4) q42
                                      let q45 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q35 q36
                                      have q46 := Tropic.X.NF.mul q9 q5 q5 q6 q43 q43 q45 (@Eq.refl (Hy ℝ) q6) q44 q44 q39
                                      have q47 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q20 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                      have q48 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
                                      have q49 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q51 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q49 q50 q48
                                      have q52 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q51 q47 q48
                                      let q54 := Tropic.Step.one q9
                                      have q55 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
                                      have q56 := Tropic.X.NF.sub _ _ _ (1 - 1) _ _ _ (Tropic.Op.subRow q9 q54 q54) (Tropic.X.NF.one q9) (Tropic.X.NF.one q9) q55
                                      have q57 := Tropic.X.NF.add q9 (Tropic.Step.zero q9) (1 - 1) q2 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ)
                                        (Tropic.X.NF.setup q9)) rfl rfl q56 q48
                                      have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q20 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q59 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q60 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q61 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q59 q60 q48
                                      have q62 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q61 q58 q48
                                      have q63 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q2 q6) q57 q46 q62
                                      have q76 := fun (q1 : ¬q2 ≤ q6) => have q66 := (fun (q7 : ¬Tropic.Cmp q9 (Tropic.Step.two q9) q10 q6) => have q53 := (Tropic.X.D.negate _ _ _ _ _
                                        (Tropic.X.D.small q9 false q10 true q6 q45 q46 q7) q52 :); have q64 := (Tropic.Step.of_zero _ _ true (Tropic.X.D.donePos _ _ _ _ q53 q63) :); have q65 := (@Iff.mpr _ (Tropic.Good q9 true true q10)
                                        (Tropic.Op.leSub q9 q2 q6) q64 :); (q1 q65 :) :); have q69 := (fun (q67 : Tropic.Good q9 false false q10) => have q68 := (@Iff.mpr _ (Tropic.Good q9 true true q10) (Tropic.Op.leSub q9 q2 q6)
                                        (Tropic.Step.of_zero _ _ true q67) :); (q1 q68 :) :); have q72 := (fun (q70 : ¬Tropic.Good q9 true false q10) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q9 q2 q6) (@Tropic.Step.sign_cover q9 q10 q70)) :);
                                        have q73 := (Tropic.X.D.good _ _ q6 _ _ _ q63 (Classical.byContradiction q72) :); have q74 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q9 q5 q6 rfl)
                                        (Tropic.X.D.doneNeg _ _ _ _ _ q73 q46 q62) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q69 q74 :)
                                      exact Classical.byContradiction q76)
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      let q2 : (NSA.Obj.El (fixed ℝ)) := 1 - 0
                                      let q3 := 0 + q2
                                      let q4 : (Hy ℝ) := hintCast (hfloor a)
                                      let q5 : (Hy ℝ) := hintCast (hfloor b)
                                      let q6 := q4 + q5
                                      let q7 := q6 * q6
                                      have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                      let q10 : (Hy ℝ) := hintCast (1 - i)
                                      let q12 := Tropic.Step.one q9
                                      let q13 := Tropic.Step.zero q9
                                      let q14 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      have q15 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q14
                                      have q16 := Tropic.X.NF.sub _ _ _ q2 _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) _ (Tropic.Op.subRow q9 q12 q13) (Tropic.X.NF.one q9) rfl q15
                                      have q17 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q14
                                      have q18 := Tropic.X.NF.add q9 q13 q2 q3 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q14 q14 rfl rfl q16 q17
                                      have q19 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      have q20 := @Cash.Proof.preB _ (Tropic.X.NF.setup q9) q5 _ _ _ 1 1 q19
                                      have q21 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                                      let q22 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      have q23 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q9) q22
                                      have q24 := @Cash.Proof.preR _ (Tropic.X.NF.setup q9) q4 _ _ _ 1 q23
                                      have q25 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                      let q26 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q5 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      let q27 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q26
                                      let q28 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q4 1 q22
                                      let q29 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q28
                                      have q30 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q27 q29
                                      have q31 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q21 q25 q30
                                      have q32 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q22
                                      have q33 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q4 _ _ _ 1 q32
                                      have q34 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                      have q35 := @Cash.Proof.preB _ (Tropic.X.NF.setup q9) q4 _ _ _ 1 1 q19
                                      have q36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                                      let q37 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q4 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      let q38 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q37
                                      have q39 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q29 q38
                                      have q40 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q34 q36 q39
                                      have q41 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q27 q38
                                      have q42 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q28 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q43 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q27 q38
                                      let q44 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) q28
                                      have q45 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q43 q44
                                      have q46 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q41 q42 q45
                                      have q47 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q31 q40 q46
                                      let q48 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q4 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      let q49 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q48
                                      let q50 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q22
                                      have q51 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q49 q50
                                      let q52 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q50 q49
                                      have q53 := Tropic.X.NF.add q9 q4 q5 q6 q49 q50 q52 (@Eq.refl (Hy ℝ) q6) (Tropic.X.NF.atom q9 q4) (Tropic.X.NF.atom q9 q5) q51
                                      let q54 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q43 q44
                                      have q55 := Tropic.X.NF.mul q9 q6 q6 q7 q52 q52 q54 (@Eq.refl (Hy ℝ) q7) q53 q53 q47
                                      have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q28 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q57 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q59 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q58 q15
                                      have q60 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q59 q57 q15
                                      have q61 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q60 q56 q15
                                      let q62 := Tropic.Op.sub q9 q3 q7
                                      let q63 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q26
                                      let q64 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q14 q63
                                      let q65 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q37
                                      let q66 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q64 q65
                                      let q67 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 2, 0⟩) q28
                                      have q68 := Tropic.X.NF.sub q9 q3 q7 q62 q14 q54 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q66 q67) (Tropic.Op.subRow q9 q3 q7) q18 q55 q61
                                      have q69 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q63 q14
                                      have q70 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q64 q65
                                      have q71 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q9) q63 q65 q14 q64 q66 q69 q70
                                      have q72 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q66 q67
                                      have q73 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q63 q65) q67 q14 q66 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q66 q67) q71 q72
                                      have q74 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q62 q12) q68 (Tropic.X.NF.one q9) q73
                                      have q75 := Tropic.X.G.sub _ _ q12 q13 q2 (Tropic.X.G.one q9 XRTrop.discrete) (Tropic.X.G.zero q9 XRTrop.discrete) (Tropic.Op.subRow q9 q12 q13)
                                      have q76 := Tropic.X.G.add _ _ q13 _ _ (Tropic.X.G.zero q9 XRTrop.discrete) q75 (@Eq.refl (Hy ℝ) q3)
                                      have q77 := Tropic.X.G.add _ _ _ _ _ (XRTrop.hInt (hfloor a)) (XRTrop.hInt (hfloor b)) rfl
                                      have q78 := Tropic.X.G.sub _ _ _ _ _ q76 (Tropic.X.G.mul _ _ _ _ _ q77 q77 rfl) (Tropic.Op.subRow q9 q3 q7)
                                      have q83 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
                                      have q84 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q58 q57 q83
                                      have q85 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q63 q65) q67 q43 q44 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ)
                                        (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q84 q56 q83
                                      let q90 := Tropic.Op.sub q9 q10 q5
                                      let q91 : (Hy ℝ) := hintCast i
                                      let q92 := Tropic.Op.sub q9 q91 q4
                                      have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q94 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q91 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
                                      let q95 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q94
                                      have q96 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q95
                                      have q97 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q93 q96
                                      have q98 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q91 q4) (Tropic.X.NF.atom q9 q91) (Tropic.X.NF.atom q9 q4) q97
                                      have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q100 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q95 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q48))
                                      have q101 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q99 q100
                                      have q102 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q92 q12) q98 (Tropic.X.NF.one q9) q101
                                      have q103 := Tropic.X.G.sub _ _ _ _ _ (XRTrop.hInt i) (XRTrop.hInt (hfloor a)) (Tropic.Op.subRow q9 q91 q4)
                                      have q106 := fun (q104 : Tropic.Good q9 true true q92) => Iff.mp (@Iff.refl _) qi1 (@Or.inl _ _ (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q91 q4) q104))
                                      have q107 := Tropic.X.Gap.pos _ _ (Tropic.X.G.gap _ _ _ q103 rfl) q106
                                      have q108 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q50 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
                                      have q109 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q110 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q109 q96
                                      have q111 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ)
                                        (Tropic.X.NF.setup q9))) q50) q95
                                      have q112 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q108 q110 q111
                                      let q114 : (Hy ℝ) := hintCast 1
                                      have q115 := Tropic.Op.aliasEq q9 q10 (q114 - q91) (Cash.NSARules.int_sub 1 i)
                                      have q116 := Tropic.Op.aliasEq q9 q114 q12 Cash.NSARules.int_one
                                      have q117 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                      have q118 := Tropic.X.NF.scale q9 q12 q114 q14 q14 0 1 0 0 rfl q116 (Tropic.X.NF.one q9) q117
                                      have q119 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q120 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q119 q15
                                      have q121 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q114 q91) q118 (Tropic.X.NF.atom q9 q91) q120
                                      have q122 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q94
                                      have q123 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q122 rfl
                                      have q124 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q94)
                                      have q125 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q117 q123 q124
                                      let q126 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q94)
                                      have q127 := Tropic.X.NF.scale q9 (q114 - q91) q10 q126 q126 0 1 0 0 (@Eq.refl Bool true) q115 q121 q125
                                      have q128 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q129 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q128 q15
                                      have q130 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q129 q124
                                      have q131 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q10 q5) q127 (Tropic.X.NF.atom q9 q5) q130
                                      have q132 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q133 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q134 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q99 q133 q83
                                      have q135 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q134 q132 q83
                                      have q138 := fun (q1 : ¬q3 ≤ q7) => have q81 := (fun (q79 : Tropic.Good q9 true true q62) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q3 q7) q79) :); have q82 := (Tropic.X.Gap.pos _ _
                                        (Tropic.X.G.gap _ _ _ q78 rfl) q81 :); have q86 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.good _ true q7 false _ _ q74 q82) q55 q85 :); have q87 := (Tropic.Step.sign_zero _ _
                                        (Tropic.Step.square q9 q6 q7 rfl) q86 :); have q88 := (fun (q11 : ¬Tropic.Good q9 false false q6) => Tropic.Step.prod_nz q9 q6 q6 q7 rfl q11 q11 q87 :); have q89 := (Tropic.Step.of_zero q9 q6 false
                                        (Classical.byContradiction q88) :); have q113 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q90 _ _ q52 q53 q89) (Tropic.X.D.good _ true q90 false _ _ q102 q107) q112 :);
                                        have q136 := (@Iff.mpr _ (Tropic.Good q9 true true q90) (Tropic.Op.leSub q9 q10 q5) (Tropic.X.D.doneNeg _ _ _ _ _ q113 q131 q135) :); (Iff.mp (@Iff.refl _) qi1 (@Or.inr (q91 ≤ q4) _ q136) :)
                                      exact Classical.byContradiction q138))
  rw [high,high,isCompl_iff,disjoint_iff,codisjoint_iff, ← wall_inf, ← wall_sup,
    wall_eq_bot,wall_eq_top]
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := Cut.dim (cut X (hintCast i) ⊓ cut X' (hintCast (1 - i)))
   let qq3 := Cut.dim (cut X (hintCast i) ⊔ cut X' (hintCast (1 - i)))
   have qq5 := @Scale.instIsStrictOrderedRingR G
   let qq6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq5 }
   let qq7 := Tropic.Step.two qq6
   let qq8 := qq3 - 1
   let qq9 := Ray.energy (X + X')
   let qq10 := Tropic.Step.one qq6
   let qq11 := Tropic.Op.sub qq6 (qq2 + (1 - qq3)) qq9
   let qq12 := qq2 - 0
   let qq13 : (Tropic.Basis qq6) := { base := 21, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq9) fun h => qq10) (Tropic.fork qq6 2 (fun h => qq8) (Tropic.fork qq6 3 (fun h => qq3) fun h => 1 - qq3)))
                                        (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => qq2) fun h => qq2 + (1 - qq3)) (Tropic.fork qq6 7 (fun h => qq11) (Tropic.fork qq6 8 (fun h => qq12) fun h => Tropic.Step.zero qq6))) }
   have qq14 := Tropic.spot_intro qq6 qq13 4 (1 - qq3) 21 rfl rfl
   have qq15 := Tropic.spot_intro qq6 qq13 6 (qq2 + (1 - qq3)) 21 rfl rfl
   have qq16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq13 5 qq2 21 rfl rfl) _ _ qq14 _ _ qq15 (@Eq.refl (Scale.R G) (qq2 + (1 - qq3)))
   have qq17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq13 7 qq11 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 0 qq9 21 rfl rfl) _ _ qq15 (@Tropic.Op.subRow qq6 _ qq9)
   have qq18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq16) _ qq17
   have qq19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq6 _ _ (@Tropic.Lin.radd qq6 _ qq8 _ (@Tropic.spot_intro qq6 _ 2 qq8 21 rfl rfl) _ _ (@Tropic.spot_intro qq6 _ 1 _ 21 rfl rfl) qq3 _ (@Tropic.spot_intro qq6 _ 3 qq3 21 rfl rfl)
     (@Tropic.Op.subRow qq6 qq3 _)) _ (@Tropic.Lin.radd qq6 _ _ _ (@Tropic.spot_intro qq6 _ 4 _ 21 rfl rfl) qq3 _ (@Tropic.spot_intro qq6 _ 3 qq3 21 rfl rfl) _ _ (@Tropic.spot_intro qq6 _ 1 _ 21 rfl rfl)
     (@Tropic.Op.subRow qq6 _ qq3))) _ qq18
   have qq20 := Tropic.Lin.ofGood _ _ true qq8 false _ _ (Tropic.spot_intro qq6 qq13 5 qq2 21 rfl rfl) (@Cut.dim_nonneg G κ C E _)
   have qq21 := Tropic.Lin.ofZero _ _ true qq8 _ qq19
   have qq22 := Tropic.Lin.plus _ _ _ _ _ qq21 (Tropic.Pack.spot (Nat.pow 21 5)) qq20
   have qq24 := @Iff.mp _ (Tropic.Good qq6 true true qq11) (@Tropic.Op.leSub qq6 _ qq9) q
   have qq25 := Tropic.Lin.ofGood _ _ _ qq8 _ _ _ (Tropic.spot_intro qq6 qq13 7 qq11 21 rfl rfl) qq24
   have qq31 := @Iff.mp (qq3 ≤ 1) (Tropic.Good qq6 true true qq8) (Tropic.Op.leSub qq6 qq3 qq10) (@Cut.unit G κ C E _)
   have qq32 := Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (Tropic.spot_intro qq6 qq13 2 qq8 21 rfl rfl) qq31
   have qq35 := Tropic.Lin.ofGood _ _ true qq11 false _ _ (Tropic.spot_intro qq6 qq13 5 qq2 21 rfl rfl) (@Cut.dim_nonneg G κ C E _)
   have qq36 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq13 _ qq11 _ qq19) (Tropic.Pack.spot (Nat.pow 21 5)) qq35
   have qq39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq13 2 qq8 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 1 qq10 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 3 qq3 21 rfl rfl) (Tropic.Op.subRow qq6 qq3 qq10)
   have qq40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq6 qq13 _ (@Tropic.Lin.radd qq6 qq13 qq12 _ (Tropic.spot_intro qq6 qq13 8 qq12 21 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq13 9 _ 21 rfl rfl) qq2 _
     (Tropic.spot_intro qq6 qq13 5 qq2 21 rfl rfl) (@Tropic.Op.subRow qq6 qq2 _))) _ qq39
   have qq41 := Tropic.Lin.rzPlus _ _ _ qq40 _ (@Tropic.Lin.rzPlus qq6 qq13 _ (@Tropic.Lin.radd qq6 qq13 _ _ qq14 qq3 _ (Tropic.spot_intro qq6 qq13 3 qq3 21 rfl rfl) qq10 _ (Tropic.spot_intro qq6 qq13 1 qq10 21 rfl rfl)
     (@Tropic.Op.subRow qq6 qq10 qq3)) _ qq18)
   have qq42 := Tropic.spot_intro qq6 qq13 9 (Tropic.Step.zero qq6) 21 rfl rfl
   have qq43 := Tropic.Lin.ofGood _ _ false qq12 false _ _ qq42 rfl
   have qq44 := Tropic.Lin.ofZero _ _ false qq12 _ qq41
   have qq45 := Tropic.Lin.plus _ _ _ _ _ qq44 (Tropic.Pack.spot (Nat.pow 21 9)) qq43
   have qq49 := Iff.mp (@near_zero G κ C E (X + X') p) (cancel o)
   have qq50 := @Iff.mp _ (¬Tropic.Cmp qq6 p qq10 qq9) (@Iff.refl _) qq49
   have qq56 := Tropic.checked qq6 qq13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 1))) 21 rfl rfl
   have qq82 := fun (qq29 : Tropic.Cmp qq6 p qq10 qq12) => have qq51 := (Tropic.Step.cmp_link _ _ _ _ qq29 (Tropic.Step.cmp_z _ _ _ _ qq50) :); have qq60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq13 1 qq10 21 rfl rfl) _ _
     (Tropic.spot_intro qq6 qq13 8 qq12 21 rfl rfl) qq29 (Tropic.Step.cmp_z _ _ _ _ qq50) (Tropic.Mag.rootMark qq6 p) :); have qq63 := (fun (qq46 : Tropic.Cmp qq6 qq7 qq12 qq8) => have qq53 := (fun (qq48 : Tropic.Good qq6 true false qq8) =>
     Tropic.Step.cmp_link _ _ _ _ qq46 qq51 (Tropic.Step.sign_zero _ _ qq48 qq31) :); have qq58 := (fun (qq47 : ¬Tropic.Cmp qq6 qq7 qq8 qq9) => have qq54 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro qq6 qq13 0 qq9 21 rfl rfl) qq47 :); have qq55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) qq54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) qq25 :);
     (Tropic.Lin.finish qq6 qq13 true qq8 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro qq6 qq13 2 qq8 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Lin.plus _ _ _ _ _ qq22 _ qq55) 0 qq56 qq53 :) :); have qq59 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq58) (Tropic.Step.cmp_link _ _ _ _ qq46 qq51) :); have qq61 := (Tropic.Mag.plus _ _ _ _ qq60 _ (@Tropic.Mag.plus qq6 qq13 p _ (@Tropic.Mag.weak qq6 qq13 p qq7 qq12 _
     (Tropic.spot_intro qq6 qq13 8 qq12 21 rfl rfl) qq8 _ (Tropic.spot_intro qq6 qq13 2 qq8 21 rfl rfl) qq46 qq51 (@Tropic.Mag.twoMark qq6 p)) _ (@Tropic.Mag.weak qq6 qq13 p qq7 qq8 _ (Tropic.spot_intro qq6 qq13 2 qq8 21 rfl rfl) qq9 _
     (Tropic.spot_intro qq6 qq13 0 qq9 21 rfl rfl) (Classical.byContradiction qq58) (Tropic.Step.cmp_link _ _ _ _ qq46 qq51) (@Tropic.Mag.twoMark qq6 p))) :); have qq62 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq6 qq13 0 qq9 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 1 qq10 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Iff.mp _ _ (@near_zero G κ C E _ p) (@cancel G κ C E p X X' o))) qq59 _ qq61
     (@Tropic.checked qq6 qq13 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ qq62 :) :); have qq64 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq6 qq13 2 qq8 21 rfl rfl) qq63 :); have qq67 := (fun
     (qq65 : Tropic.Cmp qq6 qq7 qq12 qq9) => have qq66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq13 0 qq9 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 1 qq10 21 rfl rfl) qq50 (Tropic.Step.cmp_link _ _ _ _ qq65 qq51) _
     (@Tropic.Mag.plus qq6 qq13 p _ qq60 _ (@Tropic.Mag.weak qq6 qq13 p qq7 qq12 _ (Tropic.spot_intro qq6 qq13 8 qq12 21 rfl rfl) qq9 _ (Tropic.spot_intro qq6 qq13 0 qq9 21 rfl rfl) qq65 qq51 (@Tropic.Mag.twoMark qq6 p)))
     (@Tropic.checked qq6 qq13 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ qq66 :) :); have qq68 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq6 qq13 0 qq9 21 rfl rfl) qq67 :); have qq73 := (fun
     (qq38 : ¬Tropic.Cmp qq6 qq7 qq12 qq11) => have qq69 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq6 qq13 7 qq11 21 rfl rfl) qq38 :); have qq70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 0))) qq68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) qq69 :); have qq71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) qq64 _ qq70 :); (Tropic.Lin.finish qq6 qq13 false qq12 true
     (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.spot_intro qq6 qq13 8 qq12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))))) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))))) (Tropic.Lin.plus _ _ _ _ _ qq45 _ qq71) 0 (@Tropic.checked qq6 qq13 _ 21 rfl rfl) qq51 :) :); have qq75 := (fun
     (qq37 : Tropic.Good qq6 true false qq11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq73) qq51 (Tropic.Step.sign_zero _ _ qq37 qq24) :); have qq77 := (fun (qq30 : ¬Tropic.Cmp qq6 qq7 qq11 qq9) =>
     have qq33 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq13 0 qq9 21 rfl rfl) qq30 :); have qq34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) qq32 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 0))) qq33 :); (Tropic.Lin.finish qq6 qq13 true qq11 false (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.spot_intro qq6 qq13 7 qq11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot
     (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))))
     (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))) (Tropic.Lin.plus _ _ _ _ _ qq36 _ qq34) 0
     (@Tropic.checked qq6 qq13 _ 21 rfl rfl) qq75 :) :); have qq78 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq73) qq51 :); have qq79 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq77) qq78 :);
     have qq80 := (Tropic.Mag.plus _ _ _ _ qq60 _ (@Tropic.Mag.plus qq6 qq13 p _ (@Tropic.Mag.weak qq6 qq13 p qq7 qq12 _ (Tropic.spot_intro qq6 qq13 8 qq12 21 rfl rfl) qq11 _ (Tropic.spot_intro qq6 qq13 7 qq11 21 rfl rfl)
     (Classical.byContradiction qq73) qq51 (@Tropic.Mag.twoMark qq6 p)) _ (@Tropic.Mag.weak qq6 qq13 p qq7 qq11 _ (Tropic.spot_intro qq6 qq13 7 qq11 21 rfl rfl) qq9 _ (Tropic.spot_intro qq6 qq13 0 qq9 21 rfl rfl)
     (Classical.byContradiction qq77) qq78 (@Tropic.Mag.twoMark qq6 p))) :); have qq81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq13 0 qq9 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 1 qq10 21 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@Iff.mp _ _ (@near_zero G κ C E _ p) (@cancel G κ C E p X X' o))) qq79 _ qq80 (@Tropic.checked qq6 qq13 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ qq81 :)
   have qq83 := @Iff.mpr _ (¬Tropic.Cmp qq6 p qq10 qq12) (Iff.refl (¬Grow p 1 qq12)) qq82
   have qq93 := fun (qq1 : ¬(AlmostEq p qq2 0 ∧ AlmostEq p qq3 1)) => have qq85 := (fun (qq28 : ¬Tropic.Cmp qq6 p qq10 qq8) => have qq84 := (@And.intro (AlmostEq p qq2 0) (AlmostEq p qq3 1) qq83 (@Iff.mpr _ _ (@Iff.refl _) qq28) :);
     (qq1 qq84 :) :); have qq87 := (fun (qq27 : Tropic.Good qq6 true false qq8) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq85) (Tropic.Step.cmp_z _ _ _ _ qq50) (Tropic.Step.sign_zero _ _ qq27 qq31) :); have qq89 := (fun
     (qq4 : ¬Tropic.Cmp qq6 qq7 qq8 qq9) => have qq23 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq6 qq13 0 qq9 21 rfl rfl) qq4 :); have qq26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 0))) qq23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) qq25 :); (Tropic.Lin.finish qq6 qq13 true qq8 false (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro qq6 _ 2 qq8 21 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 6)))))) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))))
     (Tropic.Lin.plus _ _ _ _ _ qq22 _ qq26) 0 (@Tropic.checked qq6 qq13 _ 21 rfl rfl) qq87 :) :); have qq90 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq85) (Tropic.Step.cmp_z _ _ _ _ qq50) :);
     have qq91 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq89) qq90 :); have qq92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 21 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@Iff.mp _ _ (@near_zero G κ C E _ p) (@cancel G κ C E p X X' o))) qq91 _ (@Tropic.Mag.plus qq6 qq13 p _ (@Tropic.Mag.weak qq6 qq13 p p qq10 _ (Tropic.spot_intro qq6 qq13 1 qq10 21 rfl rfl) qq8 _
     (Tropic.spot_intro qq6 qq13 2 qq8 21 rfl rfl) (Classical.byContradiction qq85) (Tropic.Step.cmp_z _ _ _ _ qq50) (Tropic.Mag.rootMark qq6 p)) _ (@Tropic.Mag.weak qq6 qq13 p qq7 qq8 _ (Tropic.spot_intro qq6 qq13 2 qq8 21 rfl rfl) qq9 _
     (Tropic.spot_intro qq6 qq13 0 qq9 21 rfl rfl) (Classical.byContradiction qq89) qq90 (@Tropic.Mag.twoMark qq6 p))) (@Tropic.checked qq6 qq13 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ qq92 :)
   exact Classical.byContradiction qq93)

open Reel

/-- Cut splitting is equivalent to spin-pairing cancellation. -/
theorem spin_iff (o : OppBits p X X') (j i : ℤˢ) :
    Splits p (Z.bend (spin G j)) (X.bend (spin G i)) (X'.bend (spin G (1-i))) ↔
      Ports (Z.high p j) (X.high p i) (X'.high p (1-i)) := by
  have c := o i
  unfold high at c ⊢
  rw [Splits,spin_pair,spin_pair,ports_iff c.disjoint]
  constructor <;> intro h <;> (first
                               | (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := Cut.dim (cut Z (hintCast j) ⊓ cut X (hintCast i))
                                  let q3 := cut X' (hintCast (1 - i))
                                  let q4 := Cut.dim (cut Z (hintCast j) ⊓ q3)
                                  let q5 := q2 + q4
                                  let q6 := Cut.dim (cut Z (hintCast j))
                                  have q8 := @Scale.instIsStrictOrderedRingR G
                                  let q9 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q8 }
                                  let q10 := Tropic.Step.two q9
                                  let q11 := q5 - q6
                                  let q12 := Cut.dim (cut X (hintCast i))
                                  let q13 := q6 + q12
                                  have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q15 := q13 / 2
                                  have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                  let q17 : (Scale.R G) := 1 / 4
                                  let q18 := q2 - q15 + q17
                                  let q19 := Cut.dim q3
                                  let q20 := q6 + q19
                                  let q21 := q20 / 2
                                  let q22 := q4 - q21 + q17
                                  let q23 := q18 + q22
                                  let q24 := q23 - 0
                                  let q25 := Tropic.Step.one q9
                                  let q26 := q12 + q19
                                  let q27 := q26 - 1
                                  let q28 := Tropic.Step.zero q9
                                  let q29 : (Tropic.Basis q9) := { base := 87, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q24) fun h => q25) (Tropic.fork q9 2 (fun h => q11) (Tropic.fork q9 3
                                                                     (fun h => q2) fun h => q4))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => q5) (Tropic.fork q9 6 (fun h => q6) fun h => q12)) (Tropic.fork q9 8 (fun h => q19)
                                                                     (Tropic.fork q9 9 (fun h => q26) fun h => q27)))) (Tropic.fork q9 16 (Tropic.fork q9 13 (Tropic.fork q9 11 (fun h => q13) (Tropic.fork q9 12 (fun h => q15) fun h =>
                                    q2 - q15)) (Tropic.fork q9 14 (fun h => Tropic.Op.inv q9 4) (Tropic.fork q9 15 (fun h => q17) fun h => q18))) (Tropic.fork q9 19 (Tropic.fork q9 17 (fun h => q20) (Tropic.fork q9 18 (fun h => q21)
                                    fun h => q4 - q21)) (Tropic.fork q9 20 (fun h => q22) (Tropic.fork q9 21 (fun h => q23) fun h => q28)))) }
                                  have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q29 2 q11 87 rfl rfl) _ _ (Tropic.spot_intro q9 q29 6 q6 87 rfl rfl) _ _ (Tropic.spot_intro q9 q29 5 q5 87 rfl rfl) (Tropic.Op.subRow q9 q5 q6)
                                  have q31 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q30) 2
                                  have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 _ _ (@Tropic.Lin.radd q9 _ q2 _ (@Tropic.spot_intro q9 _ 3 q2 87 rfl rfl) q4 _ (@Tropic.spot_intro q9 _ 4 q4 87 rfl rfl) q5 _
                                    (@Tropic.spot_intro q9 _ 5 q5 87 rfl rfl) rfl) 2) _ q31
                                  have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q29 10 q27 87 rfl rfl) _ _ (Tropic.spot_intro q9 q29 1 q25 87 rfl rfl) _ _ (Tropic.spot_intro q9 q29 9 q26 87 rfl rfl) (Tropic.Op.subRow q9 q26 q25)
                                  have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q29 7 q12 87 rfl rfl) _ _ (Tropic.spot_intro q9 q29 8 q19 87 rfl rfl) _ _ (Tropic.spot_intro q9 q29 9 q26 87 rfl rfl) (@Eq.refl (Scale.R G) q26)
                                  have q35 := Tropic.Lin.rzNeg q9 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 7)) (Tropic.Pack.spot (Nat.pow 87 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 9)))) q34
                                  have q36 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q33)
                                  have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q29 6 q6 87 rfl rfl) _ _ (Tropic.spot_intro q9 q29 7 q12 87 rfl rfl) _ _ (Tropic.spot_intro q9 q29 11 q13 87 rfl rfl) rfl
                                  let q38 := Tropic.Op.inv q9 2
                                  have q39 := Tropic.Op.flipMul q9 q13 q38 q15 (Tropic.Op.divRow q9 q13 2)
                                  have q40 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                                  have q41 := Tropic.Lin.rscale q9 q29 q15 (Tropic.Pack.spot (Nat.pow 87 12)) (Tropic.spot_intro q9 q29 12 q15 87 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 87 11))
                                    (Tropic.spot_intro q9 q29 11 q13 87 rfl rfl) 2 1 (Tropic.Op.scaleMul q9 q38 q13 q15 2 1 q39 q40)
                                  have q42 := Tropic.Lin.rzPlus _ _ _ q37 _ (Tropic.Lin.rzNeg _ _ _ q41)
                                  have q43 := Tropic.spot_intro q9 q29 14 (Tropic.Op.inv q9 4) 87 rfl rfl
                                  have q44 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 4)
                                  have q45 := Tropic.Lin.rscale _ _ _ _ q43 _ _ (Tropic.spot_intro q9 q29 1 q25 87 rfl rfl) _ _ q44
                                  have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q29 _ (@Tropic.Lin.radd q9 q29 _ _ (@Tropic.spot_intro q9 q29 13 _ 87 rfl rfl) q15 _ (Tropic.spot_intro q9 q29 12 q15 87 rfl rfl) q2 _
                                    (@Tropic.spot_intro q9 q29 3 q2 87 rfl rfl) (@Tropic.Op.subRow q9 q2 q15)) 2) _ q45
                                  have q47 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q46)
                                  have q48 := Tropic.Op.scaleMul _ _ _ q17 _ _ (Tropic.Op.divRow q9 q25 4) (Tropic.Op.oneRow q9)
                                  have q49 := Tropic.Lin.rscale q9 q29 q17 (Tropic.Pack.spot (Nat.pow 87 15)) (Tropic.spot_intro q9 q29 15 q17 87 rfl rfl) (Tropic.Op.inv q9 4) (Tropic.Pack.spot (Nat.pow 87 14)) q43 1 1 q48
                                  have q50 := Tropic.Lin.rzTimes q9 q29 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 14)) 1))) q49 4
                                  have q51 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q29 _ (@Tropic.Lin.radd q9 q29 _ _ (@Tropic.spot_intro q9 q29 13 _ 87 rfl rfl) q17 _ (Tropic.spot_intro q9 q29 15 q17 87 rfl rfl) q18 _
                                    (@Tropic.spot_intro q9 q29 16 q18 87 rfl rfl) rfl)) 2
                                  have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q29 6 q6 87 rfl rfl) _ _ (Tropic.spot_intro q9 q29 8 q19 87 rfl rfl) _ _ (Tropic.spot_intro q9 q29 17 q20 87 rfl rfl) rfl
                                  have q53 := Tropic.Op.flipMul q9 q20 q38 q21 (Tropic.Op.divRow q9 q20 2)
                                  have q54 := Tropic.Lin.rscale q9 q29 q21 (Tropic.Pack.spot (Nat.pow 87 18)) (Tropic.spot_intro q9 q29 18 q21 87 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 87 17))
                                    (Tropic.spot_intro q9 q29 17 q20 87 rfl rfl) 2 1 (Tropic.Op.scaleMul q9 q38 q20 q21 2 1 q53 q40)
                                  have q55 := Tropic.Lin.rzPlus _ _ _ q52 _ (Tropic.Lin.rzNeg _ _ _ q54)
                                  have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q50 _ q51) _ q55
                                  have q57 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q29 _ (@Tropic.Lin.radd q9 q29 _ _ (@Tropic.spot_intro q9 q29 19 _ 87 rfl rfl) q17 _ (Tropic.spot_intro q9 q29 15 q17 87 rfl rfl) q22 _
                                    (@Tropic.spot_intro q9 q29 20 q22 87 rfl rfl) rfl)) 2
                                  have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q29 _ (@Tropic.Lin.radd q9 q29 _ _ (@Tropic.spot_intro q9 q29 19 _ 87 rfl rfl) q21 _ (Tropic.spot_intro q9 q29 18 q21 87 rfl rfl) q4 _
                                    (@Tropic.spot_intro q9 q29 4 q4 87 rfl rfl) (@Tropic.Op.subRow q9 q4 q21)) 2) _ q57
                                  have q59 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q29 16 q18 87 rfl rfl) _ _ (Tropic.spot_intro q9 q29 20 q22 87 rfl rfl) _ _ (Tropic.spot_intro q9 q29 21 q23 87 rfl rfl) (@Eq.refl (Scale.R G) q23)
                                  have q60 := Tropic.Lin.rzNeg q9 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 16)) (Tropic.Pack.spot (Nat.pow 87 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 21)))) q59
                                  have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q60 2) _ (@Tropic.Lin.rzTimes q9 q29 _ (@Tropic.Lin.radd q9 q29 q24 _ (@Tropic.spot_intro q9 q29 0 q24 87 rfl rfl) q28 _
                                    (@Tropic.spot_intro q9 q29 22 q28 87 rfl rfl) q23 _ (Tropic.spot_intro q9 q29 21 q23 87 rfl rfl) (@Tropic.Op.subRow q9 q23 q28)) 2)
                                  have q62 := Tropic.Lin.rzPlus _ _ _ q56 _ (Tropic.Lin.rzPlus _ _ _ q58 _ q61)
                                  have q63 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzPlus _ _ _ q47 _ q62)
                                  have q64 := Tropic.Lin.ofGood _ _ false q11 true _ _ (Tropic.spot_intro q9 q29 22 q28 87 rfl rfl) (@Eq.refl (Scale.R G) q28)
                                  have q65 := Tropic.Lin.times q9 q29 false q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 22))) q64 2
                                  have q66 := Tropic.Lin.plus q9 q29 false q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 3))
                                    (Tropic.Pack.spot (Nat.pow 87 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 5)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 2))
                                    (Tropic.Pack.spot (Nat.pow 87 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 5))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 7))
                                    (Tropic.Pack.spot (Nat.pow 87 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 10)) (Tropic.Pack.spot (Nat.pow 87 1)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 6)) (Tropic.Pack.spot (Nat.pow 87 7)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 12)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 87 11)) 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 13)) (Tropic.Pack.spot (Nat.pow 87 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 87 3)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 14)) 4) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 1)) 1)))))) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 87 14)) 1))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 13)) (Tropic.Pack.spot (Nat.pow 87 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 87 16))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 6)) (Tropic.Pack.spot (Nat.pow 87 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 17))))
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 18)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 17)) 1)))))) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 19)) (Tropic.Pack.spot (Nat.pow 87 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 4)))) 2)
                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 19)) (Tropic.Pack.spot (Nat.pow 87 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 20))))) 2))
                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 16)) (Tropic.Pack.spot (Nat.pow 87 20))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 87 21))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 0)) (Tropic.Pack.spot (Nat.pow 87 22))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 87 21)))) 2))))) q63 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 22))) 2) q65
                                  have q70 := @Iff.mp _ (¬Tropic.Cmp q9 p q25 q24) (@Iff.refl _) h
                                  have q72 := @Iff.mp _ (¬Tropic.Cmp q9 p q25 q27) (@Iff.refl _) (wall_compl_dim c)
                                  have q75 := Tropic.checked q9 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 87 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 87 2)))))) 87 rfl rfl
                                  have q86 := Tropic.checked q9 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 87 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 87 2)))))) 87 rfl rfl
                                  have q88 := fun (q1 : ¬AlmostEq p q5 q6) => have q69 := (fun (q68 : ¬Tropic.Cmp q9 p q25 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q68) :); have q71 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q69) (Tropic.Step.cmp_z _ _ _ _ q70) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q29 1 q25 87 rfl rfl) _ _ (Tropic.spot_intro q9 q29 2 q11 87 rfl rfl)
                                    (Classical.byContradiction q69) (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.rootMark q9 p) :); have q77 := (fun (q67 : Tropic.Cmp q9 q10 q11 q27) => have q74 := (Tropic.Mag.weak _ _ _ _ _ _
                                    (Tropic.spot_intro q9 q29 2 q11 87 rfl rfl) _ _ (Tropic.spot_intro q9 q29 10 q27 87 rfl rfl) q67 q71 (Tropic.Mag.twoMark q9 p) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q9 q29 10 q27 87 rfl rfl) _ _ (Tropic.spot_intro q9 q29 1 q25 87 rfl rfl) q72 (Tropic.Step.cmp_link _ _ _ _ q67 q71) _ (Tropic.Mag.plus _ _ _ _ q73 _ q74) q75 :);
                                    (Tropic.Mag.finish _ _ q76 :) :); have q78 := (Tropic.Lin.ofSmall q9 q29 false q11 true q27 (Tropic.Pack.spot (Nat.pow 87 10)) (Tropic.spot_intro q9 q29 10 q27 87 rfl rfl) q77 :); have q83 := (fun
                                    (q7 : ¬Tropic.Cmp q9 q10 q11 q24) => have q79 := (Tropic.Lin.ofSmall q9 q29 false q11 true q24 (Tropic.Pack.spot (Nat.pow 87 0)) (Tropic.spot_intro q9 q29 0 q24 87 rfl rfl) q7 :);
                                    have q80 := (Tropic.Lin.times q9 q29 false q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 0))) q79 2 :); have q81 := (Tropic.Lin.plus q9 q29 false q11 (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 87 10))) q78 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 0))) 2) q80 :); (Tropic.Lin.finish q9 q29 false q11 true (Tropic.Pack.spot (Nat.pow 87 2))
                                    (@Tropic.spot_intro q9 _ 2 q11 87 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 3)) (Tropic.Pack.spot (Nat.pow 87 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 5)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 2)) (Tropic.Pack.spot (Nat.pow 87 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 5))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 7)) (Tropic.Pack.spot (Nat.pow 87 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 87 10)) (Tropic.Pack.spot (Nat.pow 87 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 87 6)) (Tropic.Pack.spot (Nat.pow 87 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 12)) 2)
                                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 11)) 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 13)) (Tropic.Pack.spot
                                    (Nat.pow 87 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 3)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 14)) 4) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 87 1)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 15)) 1) (Tropic.Pack.swap
                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 14)) 1))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 13)) (Tropic.Pack.spot
                                    (Nat.pow 87 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 16))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 6)) (Tropic.Pack.spot (Nat.pow 87 8)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 18)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 87 17)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 19)) (Tropic.Pack.spot (Nat.pow 87 18))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 87 4)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 19)) (Tropic.Pack.spot (Nat.pow 87 15))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 87 20))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 16)) (Tropic.Pack.spot (Nat.pow 87 20)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 21))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 0)) (Tropic.Pack.spot (Nat.pow 87 22))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 87 21)))) 2))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 22))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 10)))
                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 0))) 2))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q81) 1 (@Tropic.checked q9 q29 _ 87 rfl rfl) q71 :) :);
                                    have q84 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q83) q71 :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q29 2 q11 87 rfl rfl) _ _
                                    (Tropic.spot_intro q9 q29 0 q24 87 rfl rfl) (Classical.byContradiction q83) q71 (Tropic.Mag.twoMark q9 p) :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q29 0 q24 87 rfl rfl) _ _
                                    (Tropic.spot_intro q9 q29 1 q25 87 rfl rfl) q70 q84 _ (Tropic.Mag.plus _ _ _ _ q73 _ q85) q86 :); (Tropic.Mag.finish _ _ q87 :)
                                  exact Classical.byContradiction q88)
                               | (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := Cut.dim (cut Z (hintCast j) ⊓ cut X (hintCast i))
                                  let q3 := Cut.dim (cut Z (hintCast j))
                                  let q4 := Cut.dim (cut X (hintCast i))
                                  let q5 := q3 + q4
                                  have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q7 := q5 / 2
                                  have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                  let q9 : (Scale.R G) := 1 / 4
                                  let q10 := q2 - q7 + q9
                                  let q11 := cut X' (hintCast (1 - i))
                                  let q12 := Cut.dim (cut Z (hintCast j) ⊓ q11)
                                  let q13 := Cut.dim q11
                                  let q14 := q3 + q13
                                  let q15 := q14 / 2
                                  let q16 := q12 - q15 + q9
                                  let q17 := q10 + q16
                                  have q19 := @Scale.instIsStrictOrderedRingR G
                                  let q20 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q19 }
                                  let q21 := Tropic.Step.two q20
                                  let q22 := q17 - 0
                                  let q23 := q2 + q12
                                  let q24 := q23 - q3
                                  let q25 := Tropic.Op.inv q20 2
                                  have q26 := Tropic.Op.flipMul q20 q5 q25 q7 (Tropic.Op.divRow q20 q5 2)
                                  have q27 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q20 2)
                                  let q28 := Tropic.Step.one q20
                                  let q29 := Tropic.Step.zero q20
                                  let q30 := q4 + q13
                                  let q31 := q30 - 1
                                  let q32 : (Tropic.Basis q20) := { base := 87, env := Tropic.fork q20 10 (Tropic.fork q20 4 (Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q24) fun h => q28) (Tropic.fork q20 2 (fun h => q22)
                                                                      (Tropic.fork q20 3 (fun h => q3) fun h => q4))) (Tropic.fork q20 7 (Tropic.fork q20 5 (fun h => q5) (Tropic.fork q20 6 (fun h => q7) fun h => q2 - q7)) (Tropic.fork q20 8
                                                                      (fun h => q2) (Tropic.fork q20 9 (fun h => Tropic.Op.inv q20 4) fun h => q9)))) (Tropic.fork q20 16 (Tropic.fork q20 13 (Tropic.fork q20 11 (fun h => q10)
                                    (Tropic.fork q20 12 (fun h => q13) fun h => q14)) (Tropic.fork q20 14 (fun h => q15) (Tropic.fork q20 15 (fun h => q12 - q15) fun h => q12))) (Tropic.fork q20 19 (Tropic.fork q20 17 (fun h => q16)
                                    (Tropic.fork q20 18 (fun h => q17) fun h => q29)) (Tropic.fork q20 20 (fun h => q30) (Tropic.fork q20 21 (fun h => q31) fun h => q23)))) }
                                  have q33 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q20 q32 6 q7 87 rfl rfl) _ _ (Tropic.spot_intro q20 q32 5 q5 87 rfl rfl) _ _ (Tropic.Op.scaleMul q20 q25 q5 q7 2 1 q26 q27)
                                  have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q20 _ q3 _ (@Tropic.spot_intro q20 _ 3 q3 87 rfl rfl) q4 _ (@Tropic.spot_intro q20 _ 4 q4 87 rfl rfl) q5 _
                                    (@Tropic.spot_intro q20 _ 5 q5 87 rfl rfl) rfl) _ (Tropic.Lin.rzNeg _ _ _ q33)
                                  have q35 := Tropic.spot_intro q20 q32 9 (Tropic.Op.inv q20 4) 87 rfl rfl
                                  have q36 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q20 4)
                                  have q37 := Tropic.Lin.rscale _ _ _ _ q35 _ _ (Tropic.spot_intro q20 q32 1 q28 87 rfl rfl) _ _ q36
                                  have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q20 q32 _ (@Tropic.Lin.radd q20 q32 _ _ (@Tropic.spot_intro q20 q32 7 _ 87 rfl rfl) q7 _ (Tropic.spot_intro q20 q32 6 q7 87 rfl rfl) q2 _
                                    (@Tropic.spot_intro q20 q32 8 q2 87 rfl rfl) (@Tropic.Op.subRow q20 q2 q7)) 2) _ q37
                                  have q39 := Tropic.Op.scaleMul _ _ _ q9 _ _ (Tropic.Op.divRow q20 q28 4) (Tropic.Op.oneRow q20)
                                  have q40 := Tropic.Lin.rscale q20 q32 q9 (Tropic.Pack.spot (Nat.pow 87 10)) (Tropic.spot_intro q20 q32 10 q9 87 rfl rfl) (Tropic.Op.inv q20 4) (Tropic.Pack.spot (Nat.pow 87 9)) q35 1 1 q39
                                  have q41 := Tropic.Lin.rzTimes q20 q32 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 9)) 1))) q40 4
                                  have q42 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q20 q32 _ (@Tropic.Lin.radd q20 q32 _ _ (@Tropic.spot_intro q20 q32 7 _ 87 rfl rfl) q9 _ (Tropic.spot_intro q20 q32 10 q9 87 rfl rfl) q10 _
                                    (@Tropic.spot_intro q20 q32 11 q10 87 rfl rfl) rfl)) 2
                                  have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q32 3 q3 87 rfl rfl) _ _ (Tropic.spot_intro q20 q32 12 q13 87 rfl rfl) _ _ (Tropic.spot_intro q20 q32 13 q14 87 rfl rfl) rfl
                                  have q44 := Tropic.Op.flipMul q20 q14 q25 q15 (Tropic.Op.divRow q20 q14 2)
                                  have q45 := Tropic.Lin.rscale q20 q32 q15 (Tropic.Pack.spot (Nat.pow 87 14)) (Tropic.spot_intro q20 q32 14 q15 87 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 87 13))
                                    (Tropic.spot_intro q20 q32 13 q14 87 rfl rfl) 2 1 (Tropic.Op.scaleMul q20 q25 q14 q15 2 1 q44 q27)
                                  have q46 := Tropic.Lin.rzPlus _ _ _ q43 _ (Tropic.Lin.rzNeg _ _ _ q45)
                                  have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q41 _ q42) _ q46
                                  have q48 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q34 _ q38) _ q47
                                  have q49 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q20 q32 _ (@Tropic.Lin.radd q20 q32 _ _ (@Tropic.spot_intro q20 q32 15 _ 87 rfl rfl) q9 _ (Tropic.spot_intro q20 q32 10 q9 87 rfl rfl) q16 _
                                    (@Tropic.spot_intro q20 q32 17 q16 87 rfl rfl) rfl)) 2
                                  have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q20 q32 _ (@Tropic.Lin.radd q20 q32 _ _ (@Tropic.spot_intro q20 q32 15 _ 87 rfl rfl) q15 _ (Tropic.spot_intro q20 q32 14 q15 87 rfl rfl) q12 _
                                    (@Tropic.spot_intro q20 q32 16 q12 87 rfl rfl) (@Tropic.Op.subRow q20 q12 q15)) 2) _ q49
                                  have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q32 11 q10 87 rfl rfl) _ _ (Tropic.spot_intro q20 q32 17 q16 87 rfl rfl) _ _ (Tropic.spot_intro q20 q32 18 q17 87 rfl rfl) (@Eq.refl
                                    (Scale.R G) q17)
                                  have q52 := Tropic.Lin.rzNeg q20 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 11)) (Tropic.Pack.spot (Nat.pow 87 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 18)))) q51
                                  have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q52 2) _ (@Tropic.Lin.rzTimes q20 q32 _ (@Tropic.Lin.radd q20 q32 q22 _ (@Tropic.spot_intro q20 q32 2 q22 87 rfl rfl) q29 _
                                    (@Tropic.spot_intro q20 q32 19 q29 87 rfl rfl) q17 _ (Tropic.spot_intro q20 q32 18 q17 87 rfl rfl) (@Tropic.Op.subRow q20 q17 q29)) 2)
                                  have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q32 21 q31 87 rfl rfl) _ _ (Tropic.spot_intro q20 q32 1 q28 87 rfl rfl) _ _ (Tropic.spot_intro q20 q32 20 q30 87 rfl rfl)
                                    (Tropic.Op.subRow q20 q30 q28)
                                  have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q32 4 q4 87 rfl rfl) _ _ (Tropic.spot_intro q20 q32 12 q13 87 rfl rfl) _ _ (Tropic.spot_intro q20 q32 20 q30 87 rfl rfl) (@Eq.refl (Scale.R G) q30)
                                  have q56 := Tropic.Lin.rzNeg q20 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 4)) (Tropic.Pack.spot (Nat.pow 87 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 20)))) q55
                                  have q57 := Tropic.Lin.radd q20 q32 q24 (Tropic.Pack.spot (Nat.pow 87 0)) (Tropic.spot_intro q20 q32 0 q24 87 rfl rfl) q3 (Tropic.Pack.spot (Nat.pow 87 3)) (Tropic.spot_intro q20 q32 3 q3 87 rfl rfl) q23
                                    (Tropic.Pack.spot (Nat.pow 87 22)) (Tropic.spot_intro q20 q32 22 q23 87 rfl rfl) (Tropic.Op.subRow q20 q23 q3)
                                  have q58 := Tropic.Lin.rzNeg q20 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 0)) (Tropic.Pack.spot (Nat.pow 87 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 22)))) q57
                                  have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q20 q32 _ (@Tropic.Lin.radd q20 q32 q2 _ (@Tropic.spot_intro q20 q32 8 q2 87 rfl rfl) q12 _ (@Tropic.spot_intro q20 q32 16 q12 87 rfl rfl) q23 _
                                    (@Tropic.spot_intro q20 q32 22 q23 87 rfl rfl) rfl) 2) _ (Tropic.Lin.rzTimes _ _ _ q58 2)
                                  have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q56 _ q54) _ q59
                                  have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q50 _ q53) _ q60
                                  have q62 := Tropic.Lin.ofZero _ _ false q22 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q61)
                                  have q63 := Tropic.Lin.ofGood _ _ false q22 true _ _ (Tropic.spot_intro q20 q32 19 q29 87 rfl rfl) (@Eq.refl (Scale.R G) q29)
                                  have q64 := Tropic.Lin.times q20 q32 false q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 19))) q63 2
                                  have q65 := Tropic.Lin.plus q20 q32 false q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 3)) (Tropic.Pack.spot
                                    (Nat.pow 87 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                    (Tropic.Pack.spot (Nat.pow 87 5)) 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 7)) (Tropic.Pack.spot (Nat.pow 87 6))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 87 8)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 9)) 4) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 1)) 1)))))
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 87 9)) 1))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 7)) (Tropic.Pack.spot (Nat.pow 87 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 87 11))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 3)) (Tropic.Pack.spot (Nat.pow 87 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 13))))
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 14)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 13)) 1))))))) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 15)) (Tropic.Pack.spot (Nat.pow 87 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 87 16)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 15)) (Tropic.Pack.spot (Nat.pow 87 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 87 17))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 11)) (Tropic.Pack.spot (Nat.pow 87 17))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 87 18))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 2)) (Tropic.Pack.spot (Nat.pow 87 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 87 18)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 4)) (Tropic.Pack.spot (Nat.pow 87 12))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 87 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 21)) (Tropic.Pack.spot (Nat.pow 87 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 20)))))
                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 8)) (Tropic.Pack.spot (Nat.pow 87 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 22)))) 2)
                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 0)) (Tropic.Pack.spot (Nat.pow 87 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 87 22))))) 2))))) q62 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 19))) 2) q64
                                  have q69 := @Iff.mp _ (¬Tropic.Cmp q20 p q28 q24) (@Iff.refl _) h
                                  have q71 := @Iff.mp _ (¬Tropic.Cmp q20 p q28 q31) (@Iff.refl _) (wall_compl_dim c)
                                  have q74 := Tropic.checked q20 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 21)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 87 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 21)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 87 2)))))) 87 rfl rfl
                                  have q85 := Tropic.checked q20 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 87 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 87 2)))))) 87 rfl rfl
                                  have q87 := fun (q1 : ¬AlmostEq p q17 0) => have q68 := (fun (q67 : ¬Tropic.Cmp q20 p q28 q22) => q1 (@Iff.mpr _ _ (@Iff.refl _) q67) :); have q70 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q68) (Tropic.Step.cmp_z _ _ _ _ q69) :); have q72 := (Tropic.Mag.weak q20 q32 p p q28 (Tropic.Pack.spot (Nat.pow 87 1)) (Tropic.spot_intro q20 q32 1 q28 87 rfl rfl) q22
                                    (Tropic.Pack.spot (Nat.pow 87 2)) (Tropic.spot_intro q20 q32 2 q22 87 rfl rfl) (Classical.byContradiction q68) (Tropic.Step.cmp_z _ _ _ _ q69) (Tropic.Mag.rootMark q20 p) :); have q76 := (fun
                                    (q66 : Tropic.Cmp q20 q21 q22 q31) => have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q32 2 q22 87 rfl rfl) _ _ (Tropic.spot_intro q20 q32 21 q31 87 rfl rfl) q66 q70
                                    (Tropic.Mag.twoMark q20 p) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q32 21 q31 87 rfl rfl) _ _ (Tropic.spot_intro q20 q32 1 q28 87 rfl rfl) q71
                                    (Tropic.Step.cmp_link _ _ _ _ q66 q70) _ (Tropic.Mag.plus _ _ _ _ q72 _ q73) q74 :); (Tropic.Mag.finish _ _ q75 :) :); have q77 := (Tropic.Lin.ofSmall q20 q32 false q22 true q31 (Tropic.Pack.spot
                                    (Nat.pow 87 21)) (Tropic.spot_intro q20 q32 21 q31 87 rfl rfl) q76 :); have q82 := (fun (q18 : ¬Tropic.Cmp q20 q21 q22 q24) => have q78 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                    (Tropic.spot_intro q20 q32 0 q24 87 rfl rfl) q18 :); have q79 := (Tropic.Lin.times q20 q32 false q22 (Tropic.Pack.spot (Nat.pow 87 0)) q78 2 :); have q80 := (Tropic.Lin.plus q20 q32 false q22
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 21))) q77 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 0)) 2) q79 :); (Tropic.Lin.finish q20 q32 false q22 false (Tropic.Pack.spot (Nat.pow 87 2))
                                    (@Tropic.spot_intro q20 _ 2 q22 87 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 87 3)) (Tropic.Pack.spot (Nat.pow 87 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 87 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 5)) 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 7))
                                    (Tropic.Pack.spot (Nat.pow 87 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 8)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 9)) 4) (Tropic.Pack.swap (Tropic.Pack.times
                                    (Tropic.Pack.spot (Nat.pow 87 1)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 10)) 1) (Tropic.Pack.swap
                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 9)) 1))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 7)) (Tropic.Pack.spot (Nat.pow 87 10)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 11))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 3)) (Tropic.Pack.spot (Nat.pow 87 12))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 87 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 14)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 87 13)) 1))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 15)) (Tropic.Pack.spot
                                    (Nat.pow 87 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 16)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 15)) (Tropic.Pack.spot
                                    (Nat.pow 87 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 17))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 11))
                                    (Tropic.Pack.spot (Nat.pow 87 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 18))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 2)) (Tropic.Pack.spot
                                    (Nat.pow 87 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 18)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 4))
                                    (Tropic.Pack.spot (Nat.pow 87 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 21)) (Tropic.Pack.spot (Nat.pow 87 1)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 20))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 8)) (Tropic.Pack.spot (Nat.pow 87 16)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 22)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 0)) (Tropic.Pack.spot (Nat.pow 87 3)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 22))))) 2))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 19))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 87 21))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 0)) 2))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q80) 1 (@Tropic.checked q20 q32 _ 87 rfl rfl) q70 :) :);
                                    have q83 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) q70 :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q32 2 q22 87 rfl rfl) _ _
                                    (Tropic.spot_intro q20 q32 0 q24 87 rfl rfl) (Classical.byContradiction q82) q70 (Tropic.Mag.twoMark q20 p) :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q20 q32 0 q24 87 rfl rfl) _ _ (Tropic.spot_intro q20 q32 1 q28 87 rfl rfl) q69 q83 _ (Tropic.Mag.plus _ _ _ _ q72 _ q84) q85 :); (Tropic.Mag.finish _ _ q86 :)
                                  exact Classical.byContradiction q87))

/-- For beams, literal splitting. -/
theorem beam_bits {F : Bay E p} (b : F.Beam X X') (c : F.Cal Z)
    (x : X.Whole p) (x' : X'.Whole p) (z : Z.Whole p) :
    SplitBits p Z X X' := by
  intro j i; rw [← spin_iff (b.opp.bits x.integral x'.integral),
    ← spin_flip x'.integral]
  exact (b.bendZ (spin_tame i) x x').splits (c.bendZ (spin_tame j) z)

/-- Converse: literal complements and splitting imply pairing cancellation. -/
theorem split_of_bits (o : OppBits p X X') (s : SplitBits p Z X X')
    (x : X.Whole p) (x' : X'.Whole p) (z : Z.Whole p) :
    Splits p Z X X' := by
  obtain ⟨r,n,m,u,v⟩ := x.fits x'
  obtain ⟨a,n',m',b⟩ := z
  let R : Reel p := ⟨r,n,m⟩
  let Q : Reel p := ⟨a,n',m'⟩
  have sh := R.short
  have sh' := Q.short
  rw [Splits,Q.pair b,Q.pair b]
  (suffices q0 : ∀ (i : NSA.Obj.El (Edge Q)), AlmostEq p (pair (bend Z (spin G (mark Q i))) X + pair (bend Z (spin G (mark Q i))) X') 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Edge Q)) (q3 : Plot q2) => have q4 := (Plot.app (@legal_bend G κ C E q1) (@legal_auto _ _ _ (@instAllLegal G κ C E) Z q1) :); have q5 := (Plot.app (@legal_spin G q1)
        (Plot.app (@legal_mark G p Q q1) q3) :); have q6 := (Plot.app (@legal_pair G κ C E q1) (Plot.app q4 q5) :); (Plot.app q6 (@legal_auto _ _ _ (@instAllLegal G κ C E) X q1) :)
      have q9 := @legal_fun (NSA.Obj.El (Edge Q)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Edge Q)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => pair (bend Z
        (spin G (mark Q i))) X) q8
      have q10 := @instSmallEdge G p Q
      have q11 := @Scale.small_hFinite _ _ q10
      let q12 := HMeasure.count (HFinset.univ (Edge Q))
      have q13 := @testable_sub _ (HFinset.pred (HFinset.univ (Edge Q))) (@Scale.Small.testable _ _ q10)
      have q14 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q13
      have q15 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q10)
      have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Edge Q)) Scale.sum (instSummatorRElReval q12) (fun i => pair (bend Z (spin G (mark Q i))) X) q9
      have q24 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El (Edge Q)) (q19 : Plot q18) => have q20 := (Plot.app (@legal_bend G κ C E q17) (@legal_auto _ _ _ (@instAllLegal G κ C E) Z q17) :); have q21 := (Plot.app
        (@legal_spin G q17) (Plot.app (@legal_mark G p Q q17) q19) :); have q22 := (Plot.app (@legal_pair G κ C E q17) (Plot.app q20 q21) :); (Plot.app q22 (@legal_auto _ _ _ (@instAllLegal G κ C E) X' q17) :)
      have q25 := @legal_fun (NSA.Obj.El (Edge Q)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Edge Q)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => pair (bend Z
        (spin G (mark Q i))) X') q24
      have q26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Edge Q)) Scale.sum (instSummatorRElReval q12) (fun i => pair (bend Z (spin G (mark Q i))) X') q25
      have q27 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El (Edge Q)) Scale.sum (instSummatorRElReval q12)
      have q28 := @instSupportCount (Edge Q) (HFinset.univ (Edge Q))
      have q29 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ q28
      have q30 := @Scale.instIsStrictOrderedRingR G
      have q31 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q11 q15
      have q32 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q11 (@Scale.Small.testable _ _ q10) q15
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay Scale.sum false p) _ _ _ _ (Sums.add _ q16 q26) q27 sh' q0)); intro j
  rw [pair_comm _ X,pair_comm _ X',R.pair u,R.pair v]
  rw [R.sum_back (fun t => (X'.bend (spin G t)).pair _) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_pair J) (Plot.app (Plot.app (legal_bend J) (legal_auto X' J)) (Plot.app (legal_spin J) ‹Plot x›))) (legal_auto
    (bend Z (spin G (mark Q j))) J))]
  (suffices q0 : ∀ (i : NSA.Obj.El (Edge R)), AlmostEq p (pair (bend X (spin G (mark R i))) (bend Z (spin G (mark Q j))) + pair (bend X' (spin G (1 - mark R i))) (bend Z (spin G (mark Q j)))) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q8 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Edge R)) (q3 : Plot q2) => have q4 := (Plot.app (@legal_bend G κ C E q1) (@legal_auto _ _ _ (@instAllLegal G κ C E) X q1) :); have q5 := (Plot.app (@legal_spin G q1)
        (Plot.app (@legal_mark G p R q1) q3) :); have q6 := (Plot.app (@legal_pair G κ C E q1) (Plot.app q4 q5) :); have q7 := (@legal_auto _ _ _ (@instAllLegal G κ C E) (bend Z (spin G (mark Q j))) q1 :); (Plot.app q6 q7 :)
      have q9 := @legal_fun (NSA.Obj.El (Edge R)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Edge R)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => pair (bend X
        (spin G (mark R i))) (bend Z (spin G (mark Q j)))) q8
      have q10 := @instSmallEdge G p R
      have q11 := @Scale.small_hFinite _ _ q10
      let q12 := HMeasure.count (HFinset.univ (Edge R))
      have q13 := @testable_sub _ (HFinset.pred (HFinset.univ (Edge R))) (@Scale.Small.testable _ _ q10)
      have q14 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q13
      have q15 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q10)
      have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Edge R)) Scale.sum (instSummatorRElReval q12) (fun i => pair (bend X (spin G (mark R i))) (bend Z (spin G (mark Q j)))) q9
      have q24 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℤ)))
      have q30 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El (Edge R)) (q19 : Plot q18) => have q20 := (Plot.app (@legal_bend G κ C E q17) (@legal_auto _ _ _ (@instAllLegal G κ C E) X' q17) :); have q23 := (fun
        (q21 : NSA.Obj.El q17.obj) => @instSubHy._proof_1 ℤ Int.instSub 1 (mark R (q18 q21)) :); have q25 := (@legal_auto _ _ _ q24 (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 1) q17 :);
        have q26 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q25 (Plot.app (@legal_mark G p R q17) q19) :); have q27 := (Plot.app (@legal_spin G q17) (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q26) :); have q28 := (Plot.app
        (@legal_pair G κ C E q17) (Plot.app q20 q27) :); have q29 := (@legal_auto _ _ _ (@instAllLegal G κ C E) (bend Z (spin G (mark Q j))) q17 :); (Plot.app q28 q29 :)
      have q31 := @legal_fun (NSA.Obj.El (Edge R)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Edge R)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => pair (bend X'
        (spin G (1 - mark R i))) (bend Z (spin G (mark Q j)))) q30
      have q32 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Edge R)) Scale.sum (instSummatorRElReval q12) (fun i => pair (bend X' (spin G (1 - mark R i))) (bend Z (spin G (mark Q j)))) q31
      have q33 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El (Edge R)) Scale.sum (instSummatorRElReval q12)
      have q34 := @instSupportCount (Edge R) (HFinset.univ (Edge R))
      have q35 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ q34
      have q36 := @Scale.instIsStrictOrderedRingR G
      have q37 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q11 q15
      have q38 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q11 (@Scale.Small.testable _ _ q10) q15
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay Scale.sum false p) _ _ _ _ (Sums.add _ q16 q32) q33 sh q0)); intro i
  exact ((spin_iff o _ _).mpr (s _ _)).eq

theorem le_high_of_near (x : X.Integral) (y : Y.Integral) (e : X ≈ᵣ[p] Y) (i : ℤˢ) :
    X.high p i ≤ Y.high p i := by
  have q : (X.cut i).leak (Y.cut i) ≤ X.d2 Y := by
    (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Sub.leak ((X.val w).cut (hintCast i)) ((Y.val w).cut (hintCast i)) ≤ Flag.d (X.val w) (Y.val w) ^ 2 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Cut.stat_leak G κ C E (cut X (hintCast i)) (cut Y (hintCast i))
        have q2 := @id (∀ (w : NSA.Obj.El E.Ω), Sub.leak ((cut X (hintCast i)).val w) ((cut Y (hintCast i)).val w) ≤ Flag.d (X.val w) (Y.val w) ^ 2) q0
        exact Stat.le q1 (@stat_d2 G κ C E X Y) q2)); intro w
    (suffices q0 : ∀ (x13 : NSA.Obj.El (fixed ℝ)), ∀ (x14 : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x13) → (Scale.Mod G x14) → (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x13)) x13) → (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast
       (hfloor x14)) x14) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x13) (@Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x14))) (@instDecidableAnd (@LE.le
       (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x13) (@Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x14)) (@Classical.propDecidable (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x13)) (@instDecidableNot (@LE.le (NSA.Obj.El (fixed ℝ)) _
       (hintCast i) x14) (@Classical.propDecidable (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x14)))) 1 0) ((x13 - x14) ^ 2) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
        have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
        have q3 := Stage.Mark.leak (Stage.Eval.cut q1 (hintCast i)) (Stage.Eval.cut q2 (hintCast i))
        have q4 := Stage.usingHyp _ (Stage.le q3 (Stage.Eval.d q1 q2)) (Stage.Two.hyp (stage_integral q2)) (y w)
        have q5 := Stage.usingHyp _ q4 (Stage.Two.hyp (stage_integral q1)) (x w)
        exact Stage.finish _ q5 q0))
    intro a b _ _ ha hb
    rw [← ha,← hb]; split_ifs <;> (first
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      let q2 : (Hy ℝ) := hintCast (hfloor a)
                                      let q3 : (Hy ℝ) := hintCast (hfloor b)
                                      let q4 := q2 - q3
                                      let q5 := q4 ^ 2
                                      let q6 : (Hy ℝ) := hintCast i
                                      have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                      have q10 := Tropic.Step.square q8 q4 q5 (Tropic.Op.powTwo q8 q4)
                                      let q11 := Tropic.Step.one q8
                                      have q12 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                                      have q13 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q3 _ _ _ 1 1 q12
                                      have q14 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                      let q15 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                                      have q16 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) q15
                                      have q17 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q2 _ _ _ 1 q16
                                      have q18 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                                      let q19 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q3 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                                      let q20 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q19
                                      let q21 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 1 q15
                                      let q22 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q21
                                      have q23 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q20 q22
                                      have q24 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q14 q18 q23
                                      have q25 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q15
                                      have q26 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q2 _ _ _ 1 q25
                                      have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q26 rfl
                                      have q28 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q2 _ _ _ 1 1 q12
                                      have q29 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                      let q30 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                                      let q31 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q30
                                      have q32 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q22 q31
                                      have q33 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q27 q29 q32
                                      have q34 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q20 q31
                                      have q35 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q21 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                      let q36 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q20 q31
                                      let q37 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q21
                                      have q38 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q36 q37
                                      have q39 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q34 q35 q38
                                      have q40 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q24 q33 q39
                                      have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q42 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                                      let q43 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q42
                                      have q44 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q43
                                      have q45 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q41 q44
                                      have q46 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q2 q3) (Tropic.X.NF.atom q8 q2) (Tropic.X.NF.atom q8 q3) q45
                                      have q47 := Tropic.X.NF.mul _ q4 q4 q5 _ _ _ (Tropic.Op.powTwo q8 q4) q46 q46 q40
                                      have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q21 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                      have q49 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
                                      have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q52 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q51 q49
                                      have q53 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q52 q50 q49
                                      have q54 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q53 q48 q49
                                      have q55 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q11 q5) (Tropic.X.NF.one q8) q47 q54
                                      let q56 := Tropic.Op.sub q8 q11 q5
                                      let q57 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q19
                                      have q58 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q57 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
                                      let q59 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) q57
                                      let q60 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q30
                                      have q61 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q59 q60
                                      have q62 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q58 q61
                                      let q63 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) q21
                                      have q64 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q59 q60) q63
                                      have q65 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q62 q64
                                      have q66 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q56 q11) q55 (Tropic.X.NF.one q8) q65
                                      have q67 := Tropic.X.G.sub _ _ _ _ _ (XRTrop.hInt (hfloor a)) (XRTrop.hInt (hfloor b)) (Tropic.Op.subRow q8 q2 q3)
                                      have q68 := Tropic.X.G.mul _ _ _ _ _ q67 q67 (Tropic.Op.powTwo q8 q4)
                                      have q69 := Tropic.X.G.sub _ _ q11 _ _ (Tropic.X.G.one q8 XRTrop.discrete) q68 (Tropic.Op.subRow q8 q11 q5)
                                      have q74 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
                                      have q75 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q51 q50 q74
                                      have q76 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q57 q60) q63 q36 q37 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ)
                                        (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q75 q48 q74
                                      let q81 := Tropic.Op.sub q8 q6 q3
                                      let q82 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q15) q43
                                      have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q84 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q41 q83 q74
                                      have q86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q87 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
                                      have q88 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q87)
                                      have q89 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q86 q88
                                      have q90 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q6 q2) (Tropic.X.NF.atom q8 q6) (Tropic.X.NF.atom q8 q2) q89
                                      have q91 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q6 q2)) (Tropic.Op.leSub q8 q6 q2) (And.left qi1)
                                      have q92 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q93 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q92 q86 q74
                                      have q94 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q81 _ _ _ q90 q91) q93
                                      let q95 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q15
                                      have q96 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) q95 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q87)
                                      have q97 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q87) q95)
                                      have q98 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q96 q86 q97
                                      have q99 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q41 q88
                                      have q100 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q6 q3) (Tropic.X.NF.atom q8 q6) (Tropic.X.NF.atom q8 q3) q99
                                      have q101 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q102 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q103 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q101 q102 q74
                                      have q107 := fun (q1 : ¬1 ≤ q5) => have q72 := (fun (q70 : Tropic.Good q8 true true q56) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q11 q5) q70) :); have q73 := (Tropic.X.Gap.pos _ _
                                        (Tropic.X.G.gap _ _ _ q69 rfl) q72 :); have q77 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.good _ true q5 false _ _ q66 q73) q47 q76 :); have q79 := (fun (q9 : ¬Tropic.Good q8 false false q4) =>
                                        Tropic.Step.prod_nz q8 q4 q4 q5 (Tropic.Op.powTwo q8 q4) q9 q9 (Tropic.Step.sign_zero _ _ q10 q77) :); have q80 := (Tropic.Step.of_zero q8 q4 true (Classical.byContradiction q79) :);
                                        have q85 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q81 _ _ q82 q46 q80) q84 :); have q104 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q85 q94 q98) q100 q103 :);
                                        have q105 := (@Iff.mpr _ (Tropic.Good q8 true true q81) (Tropic.Op.leSub q8 q6 q3) q104 :); (Iff.mp (Iff.refl (¬q6 ≤ q3)) (And.right qi1) q105 :)
                                      exact Classical.byContradiction q107)
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      have q3 := Tropic.Step.square ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hintCast (hfloor a) - hintCast (hfloor b)) ((hintCast (hfloor a) - hintCast
                                        (hfloor b)) ^ 2) (@Tropic.Op.powTwo _ _)
                                      have q4 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 ((hintCast (hfloor a) - hintCast (hfloor b)) ^ 2))) => q1 q3
                                      exact Classical.byContradiction q4))
  rw [high,high,wall_le]
  (set_option backward.isDefEq.respectTransparency false in
   have qq3 := @Scale.instIsStrictOrderedRingR G
   let qq4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq3 }
   let qq5 := Cut.leak (cut X (hintCast i)) (cut Y (hintCast i))
   let qq6 := Tropic.Step.one qq4
   let qq7 := Tropic.Op.sub qq4 qq5 (d2 X Y)
   let qq8 : (Tropic.Basis qq4) := { base := 7, env := Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => d2 X Y) fun h => qq6) (Tropic.fork qq4 2 (fun h => qq5) fun h => qq7) }
   have qq10 := @Iff.mp _ (Tropic.Good qq4 true true qq7) (Tropic.Op.leSub qq4 qq5 (d2 X Y)) q
   have qq11 := Tropic.Lin.ofGood _ _ _ qq5 _ _ _ (Tropic.spot_intro qq4 qq8 3 qq7 7 rfl rfl) qq10
   have qq17 := @Iff.mp _ (¬Tropic.Cmp qq4 p qq6 (d2 X Y)) (Iff.refl (¬Grow p 1 (d2 X Y))) e
   have qq18 := @Cut.nonneg G κ C E (cut X (hintCast i)) (cut Y (hintCast i))
   have qq27 := Tropic.checked qq4 qq8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have qq29 := fun (qq1 : ¬Cut.Below p (cut X (hintCast i)) (cut Y (hintCast i))) => have qq16 := (fun (qq15 : ¬Tropic.Cmp qq4 p qq6 qq5) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq15) :); have qq20 := (fun
     (qq14 : Tropic.Good qq4 true true qq5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq16) (Tropic.Step.cmp_z _ _ _ _ qq17) (Tropic.Step.sign_zero qq4 qq5 qq18 qq14) :); have qq22 := (fun (qq2 : ¬Tropic.Cmp qq4
     (Tropic.Step.two qq4) qq5 (d2 X Y)) => have qq9 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq4 qq8 0 (d2 X Y) 7 rfl rfl) qq2 :); have qq12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 0))) qq9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) qq11 :); have qq13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq4 _ _ qq5 _ (@Tropic.Lin.radd qq4 _ _ _ (@Tropic.spot_intro qq4 _ 3 _ 7 rfl rfl) _ _
     (@Tropic.spot_intro qq4 _ 0 _ 7 rfl rfl) qq5 _ (@Tropic.spot_intro qq4 _ 2 qq5 7 rfl rfl) (@Tropic.Op.subRow qq4 qq5 _))) _ qq12 :); (Tropic.Lin.finish qq4 qq8 true qq5 true (Tropic.Pack.spot (Nat.pow 7 2))
     (@Tropic.spot_intro qq4 _ 2 qq5 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) qq13 0 (@Tropic.checked qq4 qq8 _ 7 rfl rfl) qq20 :) :); have qq23 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq16) (Tropic.Step.cmp_z _ _ _ _ qq17) :); have qq24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq22) qq23 :); have qq25 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq4 qq8 1 qq6 7 rfl rfl) _ _ (Tropic.spot_intro qq4 qq8 2 qq5 7 rfl rfl) (Classical.byContradiction qq16) (Tropic.Step.cmp_z _ _ _ _ qq17) (Tropic.Mag.rootMark qq4 p) :); have qq26 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq4 qq8 2 qq5 7 rfl rfl) _ _ (Tropic.spot_intro qq4 qq8 0 (d2 X Y) 7 rfl rfl) (Classical.byContradiction qq22) qq23 (Tropic.Mag.twoMark qq4 p) :); have qq28 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq4 qq8 0 (d2 X Y) 7 rfl rfl) _ _ (Tropic.spot_intro qq4 qq8 1 qq6 7 rfl rfl) qq17 qq24 _ (Tropic.Mag.plus _ _ _ _ qq25 _ qq26) qq27 :); (Tropic.Mag.finish _ _ qq28 :)
   exact Classical.byContradiction qq29)

theorem Near.high (e : X ≈ᵣ[p] Y) (x : X.Integral) (y : Y.Integral) (i) :
    X.high p i = Y.high p i :=
  le_antisymm (le_high_of_near x y e i) (le_high_of_near y x e.symm i)

theorem over_of_le (x : X.Whole p) (y : Y.Whole p)
    (h : ∀ i, X.high p i ≤ Y.high p i) : X.over Y =ₐ[p] 0 := by
  obtain ⟨r,n,m,a,b⟩ := x.fits y
  let R : Reel p := ⟨r,n,m⟩
  have sh := R.short
  rw [R.over a b]
  (suffices q0 : ∀ (i : NSA.Obj.El (Edge R)), AlmostEq p (Cut.leak (cut X (hintCast (mark R i))) (cut Y (hintCast (mark R i)))) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q14 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Edge R)) (q3 : Plot q2) => have q4 := (Plot.app (@legal_cut G κ C E q1) (@legal_auto _ _ _ (@instAllLegal G κ C E) X q1) :); have q7 := (fun
        (q5 : NSA.Obj.El q1.obj) => @hintCast._proof_1 ℝ Real.instIntCast (mark R (q2 q5)) :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q1 :); have q9 := (Transfer.Prog.plot_push _
        (fun ρ => ℤ) q8 (Plot.app (@legal_mark G p R q1) q3) :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ q4 (fun i => hintCast (mark R (q2 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q7 q9) :); have q11 := (Plot.app (@legal_cut G κ C E q1)
        (@legal_auto _ _ _ (@instAllLegal G κ C E) Y q1) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ q11 (fun i => hintCast (mark R (q2 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q7 q9) :);
        (Plot.app (Plot.app (@Cut.legal_leak G κ C E q1) q10) q12 :)
      have q15 := @legal_fun (NSA.Obj.El (Edge R)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Edge R)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Cut.leak
        (cut X (hintCast (mark R i))) (cut Y (hintCast (mark R i)))) q14
      have q16 := @instSmallEdge G p R
      have q17 := @Scale.small_hFinite _ _ q16
      have q18 := @testable_sub _ (HFinset.pred (HFinset.univ (Edge R))) (@Scale.Small.testable _ _ q16)
      have q19 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q18
      have q20 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q16)
      have q21 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Edge R)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Edge R)))) (fun i => Cut.leak (cut X (hintCast (mark R i))) (cut Y (hintCast (mark R i)))) q15
      have q22 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El (Edge R)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Edge R))))
      have q23 := @instSupportCount (Edge R) (HFinset.univ (Edge R))
      have q24 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q19 q20 _ q23
      have q25 := @Scale.instIsStrictOrderedRingR G
      have q26 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q17 q20
      have q27 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q17 (@Scale.Small.testable _ _ q16) q20
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay Scale.sum false p) _ _ _ _ q21 q22 sh q0)); intro i
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hintCast (mark R i)
   let q3 := Cut.leak (cut X q2) (cut Y q2)
   have q4 := Iff.mp (@wall_le G κ C E p (cut X q2) (cut Y q2)) (h (mark R i))
   have q5 := @Scale.instIsStrictOrderedRingR G
   let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 p q7 q3) (@Iff.refl _) q4
   let q10 := q3 - 0
   have q11 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3) fun h => q7) (Tropic.fork q6 2 (fun h => q10) fun h => Tropic.Step.zero q6) }) 2 q10 7 rfl rfl
   have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3) fun h => q7) (Tropic.fork q6 2 (fun h => q10) fun h => Tropic.Step.zero q6) }) 3 (Tropic.Step.zero q6) 7 rfl rfl
   have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3) fun h => q7) (Tropic.fork q6 2 (fun h => q10) fun h => Tropic.Step.zero q6) }) 0 q3 7 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.subRow q6 q3 (Tropic.Step.zero q6))
   have q15 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzNeg _ _ _ q14)
   have q16 := Tropic.Lin.ofGood _ _ false q10 false _ _ q12 rfl
   have q25 := fun (q1 : ¬AlmostEq p q3 0) => have q19 := (fun (q18 : ¬Tropic.Cmp q6 p q7 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19)
     (Tropic.Step.cmp_z _ _ _ _ q8) :); have q22 := (fun (q9 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q10 q3) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q13 q9) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 2 q10 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q17) 0 (@Tropic.checked q6 _ _ 7 rfl rfl) q20 :) :);
     have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q20 :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 q3 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q8 q23 _
     (@Tropic.Mag.plus q6 _ p _ (@Tropic.Mag.weak q6 _ p p q7 _ (@Tropic.spot_intro q6 _ 1 q7 7 rfl rfl) q10 _ q11 (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rootMark q6 p)) _
     (@Tropic.Mag.weak q6 _ p _ q10 _ q11 q3 _ q13 (Classical.byContradiction q22) q20 (@Tropic.Mag.twoMark q6 p))) (@Tropic.checked q6 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :)
   exact Classical.byContradiction q25)

theorem over_comm (X Y : E.Ray) : X.over Y - Y.over X = X.tr - Y.tr := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.over (X.val w) (Y.val w) - Flag.over (Y.val w) (X.val w) = Flag.tr (X.val w) - Flag.tr (Y.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Stat.sub (@stat_over G κ C E X Y) (@stat_over G κ C E Y X)
      have q2 := Stat.sub (@stat_tr G κ C E X) (@stat_tr G κ C E Y)
      exact Stat.same q1 q2 (id q0))); intro w; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → max (x - y) 0 - max (y - x) 0 = x - y from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                                                    have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                                                    have q3 := Stage.Val.sub (Stage.Eval.over q1 q2) (Stage.Eval.over q2 q1)
                                                    have q4 := Stage.Val.sub (Stage.Eval.tr q1) (Stage.Eval.tr q2)
                                                    exact Stage.finish _ (Stage.eq q3 q4) q0)); intros; (set_option backward.isDefEq.respectTransparency false in
                                                                                                         rename_i qi1 qi2 _ _
                                                                                                         let q2 := max (qi1 - qi2) 0
                                                                                                         let q3 := max (qi2 - qi1) 0
                                                                                                         let q4 := q2 - q3
                                                                                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                         let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                                         let q7 := Tropic.Op.sub q6 q2 (qi1 - qi2)
                                                                                                         let q8 := Tropic.Step.zero q6
                                                                                                         let q9 := Tropic.Op.sub q6 q2 q8
                                                                                                         let q10 := Tropic.Op.sub q6 q3 (qi2 - qi1)
                                                                                                         let q11 := Tropic.Op.sub q6 q3 q8
                                                                                                         let q12 := Tropic.Op.sub q6 q4 (qi1 - qi2)
                                                                                                         let q13 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => qi1 - qi2)
                                                                                                                                            (Tropic.fork q6 1 (fun h => qi2) fun h => qi1)) (Tropic.fork q6 3 (fun h => q7) (Tropic.fork q6 4
                                                                                                                                            (fun h => q2) fun h => q9))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q8) (Tropic.fork q6 7
                                                                                                           (fun h => qi2 - qi1) fun h => q10)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q3) fun h => q11) (Tropic.fork q6 11 (fun h => q4)
                                                                                                           fun h => q12))) }
                                                                                                         have q14 := Tropic.spot_intro q6 q13 0 (qi1 - qi2) 25 rfl rfl
                                                                                                         have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 3 q7 25 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q6 q13 4 q2 25 rfl rfl)
                                                                                                           (Tropic.Op.subRow q6 q2 (qi1 - qi2))
                                                                                                         have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 5 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl) _ _
                                                                                                           (Tropic.spot_intro q6 q13 4 q2 25 rfl rfl) (Tropic.Op.subRow q6 q2 q8)
                                                                                                         have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                                                                         have q18 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q6 q13 1 qi2 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 qi1 25 rfl rfl)
                                                                                                           (Tropic.Op.subRow q6 qi1 qi2)
                                                                                                         have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q17
                                                                                                         have q20 := Tropic.spot_intro q6 q13 7 (qi2 - qi1) 25 rfl rfl
                                                                                                         have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 8 q10 25 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro q6 q13 9 q3 25 rfl rfl)
                                                                                                           (Tropic.Op.subRow q6 q3 (qi2 - qi1))
                                                                                                         have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q11 _
                                                                                                           (@Tropic.spot_intro q6 q13 10 q11 25 rfl rfl) q8 _ (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl) q3 _
                                                                                                           (Tropic.spot_intro q6 q13 9 q3 25 rfl rfl) (@Tropic.Op.subRow q6 q3 q8)))
                                                                                                         have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _
                                                                                                           (@Tropic.spot_intro q6 q13 7 _ 25 rfl rfl) qi1 _ (Tropic.spot_intro q6 q13 2 qi1 25 rfl rfl) qi2 _
                                                                                                           (Tropic.spot_intro q6 q13 1 qi2 25 rfl rfl) (@Tropic.Op.subRow q6 qi2 qi1))) _ q22
                                                                                                         have q24 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q23)
                                                                                                         have q25 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8)
                                                                                                         have q26 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl) q25
                                                                                                         have q27 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) q26 2
                                                                                                         have q29 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro q6 q13 2 qi1 25 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 qi2 25 rfl rfl)
                                                                                                           (Tropic.Op.subRow q6 qi2 qi1)
                                                                                                         have q30 := Tropic.Lin.rzPlus _ _ _ q29 _ (@Tropic.Lin.rzPlus q6 q13 _ (@Tropic.Lin.rzNeg q6 q13 _ q21) _
                                                                                                           (@Tropic.Lin.radd q6 q13 q11 _ (@Tropic.spot_intro q6 q13 10 q11 25 rfl rfl) q8 _ (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl) q3 _
                                                                                                           (Tropic.spot_intro q6 q13 9 q3 25 rfl rfl) (@Tropic.Op.subRow q6 q3 q8)))
                                                                                                         have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q13 _ q18 _ (@Tropic.Lin.rzPlus q6 q13 _
                                                                                                           (@Tropic.Lin.rzNeg q6 q13 _ q15) _ q16)) _ q30
                                                                                                         have q32 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8)
                                                                                                         have q33 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl) q32
                                                                                                         have q34 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q33 2
                                                                                                         have q35 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q31) _ q34
                                                                                                         have q38 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q6 q13 8 q10 25 rfl rfl) (Tropic.Op.maxX q6 (qi2 - qi1) q8)
                                                                                                         let q40 := Tropic.Step.two q6
                                                                                                         have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q4 _
                                                                                                           (@Tropic.spot_intro q6 q13 11 q4 25 rfl rfl) q3 _ (Tropic.spot_intro q6 q13 9 q3 25 rfl rfl) q2 _
                                                                                                           (Tropic.spot_intro q6 q13 4 q2 25 rfl rfl) (@Tropic.Op.subRow q6 q2 q3))) _ (@Tropic.Lin.rzNeg q6 q13 _
                                                                                                           (@Tropic.Lin.radd q6 q13 q12 _ (Tropic.spot_intro q6 q13 12 q12 25 rfl rfl) _ _ q14 q4 _ (@Tropic.spot_intro q6 q13 11 q4 25 rfl rfl)
                                                                                                           (@Tropic.Op.subRow q6 q4 _)))
                                                                                                         have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ q21) _ q42
                                                                                                         have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q13 _ q18 _ (@Tropic.Lin.rzPlus q6 q13 _ q16 _ q29)) _ q43
                                                                                                         have q45 := Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl) rfl
                                                                                                         have q46 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q45
                                                                                                         have q68 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q11 _
                                                                                                           (Tropic.spot_intro q6 q13 10 q11 25 rfl rfl) q8 _ (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl) q3 _
                                                                                                           (Tropic.spot_intro q6 q13 9 q3 25 rfl rfl) (@Tropic.Op.subRow q6 q3 q8)))
                                                                                                         have q69 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzPlus _ _ _ q68 _ q42)
                                                                                                         have q70 := Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q6 q13 6 q8 25 rfl rfl) rfl
                                                                                                         have q71 := Tropic.Lin.plus _ _ _ _ _ q69 (Tropic.Pack.spot (Nat.pow 25 6)) q70
                                                                                                         have q84 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q6 q13 10 q11 25 rfl rfl) (Tropic.Op.maxY q6 (qi2 - qi1) q8)
                                                                                                         have q96 := fun (q1 : ¬q4 = qi1 - qi2) => have q51 := (fun (q50 : Tropic.Good q6 false false q12) => q1 (@Iff.mpr _ _
                                                                                                           (@Tropic.Op.eqSub q6 q4 _) q50) :); have q63 := (fun (q28 : ¬Tropic.Good q6 false false q7) =>
                                                                                                           have q36 := (Tropic.Step.of_zero _ q9 true (Tropic.Op.maxComp q6 (qi1 - qi2) q8 q28) :);
                                                                                                           have q37 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q13 5 q9 25 rfl rfl) q36 :);
                                                                                                           have q47 := (Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q6 q13 5 q9 25 rfl rfl) (Tropic.Op.maxComp q6
                                                                                                           (qi1 - qi2) q8 q28) :); have q53 := (fun (q41 : Tropic.Good q6 false false q10) => have q48 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
                                                                                                           (Tropic.spot_intro q6 q13 8 q10 25 rfl rfl) q41 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 5))) q47 (Tropic.Pack.spot (Nat.pow 25 8)) q48 :); (Tropic.Lin.finish q6 q13 false q12 true (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 12)) (Tropic.spot_intro q6 q13 12 q12 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5))
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))))
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.spot (Nat.pow 25 8))))
                                                                                                           (Tropic.Lin.plus _ _ _ _ _ q46 _ q49) 0 (@Tropic.checked q6 q13 _ 25 rfl rfl) q51 :) :); have q55 := (fun
                                                                                                           (q39 : Tropic.Cmp q6 q40 q7 q11) => Tropic.Step.cmp_link _ _ _ _ q39 q28 (Tropic.Op.maxComp q6 (qi2 - qi1) q8 q53) :);
                                                                                                           have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 10 q11 25 rfl rfl) q55 :);
                                                                                                           have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q38 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 10))) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q37 _ q57 :);
                                                                                                           have q61 := (fun (q59 : Tropic.Good q6 true true q7) => have q60 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q6
                                                                                                           (qi1 - qi2) q8) q59 :); (q28 q60 :) :); (Tropic.Lin.finish q6 q13 true q7 true (Tropic.Pack.spot (Nat.pow 25 3))
                                                                                                           (Tropic.spot_intro q6 q13 3 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))))
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 2)))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 9))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) 2)) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 10)))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q58) 0 (@Tropic.checked q6 q13 _ 25 rfl rfl) q61 :) :);
                                                                                                           have q64 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q63) :); have q65 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
                                                                                                           (Tropic.spot_intro q6 q13 3 q7 25 rfl rfl) q64 :); have q74 := (fun (q72 : Tropic.Cmp q6 q40 q12 q7) =>
                                                                                                           Tropic.Step.cmp_link _ _ _ _ q72 q51 (Classical.byContradiction q63) :); have q75 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                                           (Tropic.spot_intro q6 q13 3 q7 25 rfl rfl) q74 :); have q79 := (fun (q67 : ¬Tropic.Cmp q6 q40 q12 q11) =>
                                                                                                           have q76 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q13 10 q11 25 rfl rfl) q67 :);
                                                                                                           have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q75 (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 10)) q76 :); (Tropic.Lin.finish q6 q13 false q12 true (Tropic.Pack.spot (Nat.pow 25 12))
                                                                                                           (Tropic.spot_intro q6 q13 12 q12 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12))
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))) (Tropic.Pack.spot (Nat.pow 25 6)))
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.spot (Nat.pow 25 10))))
                                                                                                           (Tropic.Lin.plus _ _ _ _ _ q71 _ q77) 0 (@Tropic.checked q6 q13 _ 25 rfl rfl) q51 :) :); have q81 := (fun
                                                                                                           (q66 : ¬Tropic.Good q6 false false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q51 (Tropic.Op.maxComp q6
                                                                                                           (qi2 - qi1) q8 q66) :); have q82 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q81) :);
                                                                                                           have q83 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q6 q13 8 q10 25 rfl rfl) q82 :);
                                                                                                           have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q83 (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 10)) q84 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q65 _ q85 :);
                                                                                                           have q87 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) _ q86 :); have q91 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
                                                                                                           (Tropic.spot_intro q6 q13 8 q10 25 rfl rfl) (Classical.byContradiction q81) :); have q94 := (fun
                                                                                                           (q88 : Tropic.Good q6 true true q9) => have q89 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q6 (qi1 - qi2) q8) q88 :);
                                                                                                           have q90 := (Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q6 q13 5 q9 25 rfl rfl) q89 :);
                                                                                                           have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q90 (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 8)) q91 :); (Tropic.Lin.finish q6 q13 false q12 true (Tropic.Pack.spot (Nat.pow 25 12))
                                                                                                           (Tropic.spot_intro q6 q13 12 q12 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5))
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))))
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot
                                                                                                           (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.spot (Nat.pow 25 8))))
                                                                                                           (Tropic.Lin.plus _ _ _ _ _ q46 _ q92) 0 (@Tropic.checked q6 q13 _ 25 rfl rfl) q51 :) :);
                                                                                                           (Tropic.Lin.finish q6 q13 true q9 true (Tropic.Pack.spot (Nat.pow 25 5)) (@Tropic.spot_intro _ _ 5 _ 25 rfl rfl) (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                              (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5))
                                                                                                              (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
                                                                                                              (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                              (Nat.pow 25 9)))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 6)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.spot
                                                                                                              (Nat.pow 25 10))))) q87 0 (@Tropic.checked q6 q13 _ 25 rfl rfl) q94 :)
                                                                                                         exact Classical.byContradiction q96)

theorem over_nonneg (X Y : E.Ray) : 0 ≤ X.over Y := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), 0 ≤ Flag.over (X.val w) (Y.val w) from (by
      set_option backward.isDefEq.respectTransparency false in
      exact Stat.le (@stat_zero G κ C E) (@stat_over G κ C E X Y) (id q0))); intro w; 
                    (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → 0 ≤ max (x - y) 0 from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let q1 := stageOf (X.val w) (Y.val w)
                        have q2 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) q1
                        have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) q1
                        have q4 := Stage.le (@Stage.zero G κ C (E.V w) (X.val w) (Y.val w) q1) (Stage.Eval.over q2 q3)
                        exact Stage.finish _ q4 q0)); intros; (set_option backward.isDefEq.respectTransparency false in
                                                               rename_i qi1 qi2 _ _
                                                               let q2 := max (qi1 - qi2) 0
                                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                               let q5 := Tropic.Step.zero q4
                                                               let q6 := Tropic.Op.sub q4 q2 q5
                                                               let q7 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => q2) }
                                                               have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q4 q7 1 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q7 2 q2 7 rfl rfl)
                                                                 (Tropic.Op.subRow q4 q2 q5)
                                                               have q9 := Tropic.Lin.ofZero q4 q7 true q2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Lin.rzNeg _ _ _ q8)
                                                               have q10 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5)
                                                               have q11 := Tropic.Lin.ofGood q4 q7 true q2 false q5 (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q4 q7 1 q5 7 rfl rfl) q10
                                                               have q12 := Tropic.Lin.ofGood q4 q7 true q2 false q6 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q4 q7 0 q6 7 rfl rfl) (Tropic.Op.maxY q4 (qi1 - qi2) q5)
                                                               have q13 := Tropic.Lin.plus q4 q7 true q2 (Tropic.Pack.spot (Nat.pow 7 1)) q11 (Tropic.Pack.spot (Nat.pow 7 0)) q12
                                                               have q14 := Tropic.Lin.plus q4 q7 true q2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q9 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 0))) q13
                                                               have q15 := Tropic.checked q4 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot
                                                                 (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 2)) 1))) 7 rfl rfl
                                                               have q17 := fun (q1 : ¬0 ≤ q2) => Tropic.Lin.finish _ _ _ _ false _ (Tropic.spot_intro q4 q7 2 q2 7 rfl rfl) _ q14 0 q15 q1
                                                               exact Classical.byContradiction q17)

set_option maxHeartbeats 4000000 in
theorem near_of_over (x : X.Whole p) (y : Y.Whole p)
    (a : X.over Y =ₐ[p] 0) (b : Y.over X =ₐ[p] 0) : X ≈ᵣ[p] Y := by
  obtain ⟨r,n,m,x,y⟩ := x.fits y
  let R : Reel p := ⟨r,n,m⟩
  have z : X.d2 Y ≤ (2*G.res' r R.mod) * (X.over Y + Y.over X) := by
    (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.d (X.val w) (Y.val w) ^ 2 ≤ 2 * Scale.res' G (hintCast r) (mod R) * (Flag.over (X.val w) (Y.val w) + Flag.over (Y.val w) (X.val w)) from (by
        set_option backward.isDefEq.respectTransparency false in
        exact Stat.le (@stat_d2 G κ C E X Y) (@Stat.mul G κ C E _ _ (@Stat.add G κ C E _ _ _ _ (@stat_over G κ C E X Y) (@stat_over G κ C E Y X)) _) (id q0))); intro w; 
                      (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → hintCast (hfloor x) = x ∧ hintCast (-r) ≤ x ∧ x ≤ hintCast r → hintCast (hfloor y) = y ∧ hintCast
                         (-r) ≤ y ∧ y ≤ hintCast r → (x - y) ^ 2 ≤ 2 * hintCast r * (max (x - y) 0 + max (y - x) 0) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                          have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w))
                          have q3 := Stage.Val.add (Stage.Eval.over q1 q2) (Stage.Eval.over q2 q1)
                          have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q5 := Stage.Scalar.mul (@Stage.scalar_default G 2) (Stage.scalar_rep _ (@mod G p R))
                          have q6 := Stage.le (Stage.Eval.d q1 q2) (Stage.Val.mul_l q3 q5)
                          have q7 := Stage.usingHyp _ q6 (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q2 _ r)) (y w)
                          have q8 := Stage.usingHyp _ q7 (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ r)) (x w)
                          have q9 := @id (∀ (x28 : NSA.Obj.El (fixed ℝ)), ∀ (x29 : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x28) → (Scale.Mod G x29) → (hintCast (hfloor x28) = x28 ∧ hintCast (-r) ≤ x28 ∧ x28 ≤ hintCast r) → (hintCast
                            (hfloor x29) = x29 ∧ hintCast (-r) ≤ x29 ∧ x29 ≤ hintCast r) → @LE.le (NSA.Obj.El (fixed ℝ)) _ ((x28 - x29) ^ 2) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul
                            (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (hintCast r)) (max (x28 - x29) 0 + max (x29 - x28) 0))) q0
                          exact Stage.finish _ q8 q9))
    push_cast; intro u v _ _ hu hv
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := fixed ℝ
     let q3 := u - v
     let q4 := q3 ^ 2
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q6 : (Hy ℝ) := hintCast r
     let q7 := 2 * q6
     let q8 := max q3 0
     let q9 := v - u
     let q10 := max q9 0
     let q11 := q8 + q10
     let q12 := q7 * q11
     have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q14 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
     let q15 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) u 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14))
     have q16 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q17 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) v 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14))
     let q18 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q17
     have q19 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q18
     have q20 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q16 q19
     have q21 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 v u) (Tropic.X.NF.atom q14 v) (Tropic.X.NF.atom q14 u) q20
     have q22 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q23 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q24 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q10 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14))
     let q25 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q24
     have q26 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q25
     have q27 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q23 q26
     have q28 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q22 q27 q26
     have q29 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q10 q9) (Tropic.X.NF.atom q14 q10) q21 q28
     have q30 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14))
     have q31 := @Cash.Proof.preB _ (Tropic.X.NF.setup q14) v _ _ _ 1 1 q30
     have q32 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q31 rfl
     have q33 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q17
     have q34 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) u _ _ _ 1 q33
     have q35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
     have q36 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q24
     have q37 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) v (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q24 q24 1 q36
     have q38 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 (@Eq.refl Bool true)
     let q39 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) u 1 q17
     let q40 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q39
     let q41 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) v 1 q24
     let q42 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q41
     have q43 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q40 q42
     have q44 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q35 q38 q43
     let q45 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) v 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14))
     let q46 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q45
     let q47 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q42 q40
     have q48 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q46 q47
     have q49 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q32 q44 q48
     let q50 := Tropic.Op.sub q14 q10 q9
     let q51 := Tropic.Op.mul q14 v q50
     have q52 := Tropic.X.NF.mul _ v _ q51 _ _ _ rfl (Tropic.X.NF.atom q14 v) q29 q49
     let q55 := Tropic.Op.mul q14 v v
     let q59 := Tropic.Op.mul q14 v q6
     let q60 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q6 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14))
     have q61 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q60
     have q62 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) v _ _ _ 1 q61
     have q63 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q62 rfl
     let q64 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) v 1 q60
     let q65 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q64
     have q66 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q65 q46
     have q67 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q63 q32 q66
     let q68 : (Hy ℝ) := -hintCast r
     let q69 := Tropic.Op.sub q14 q68 v
     let q70 := Tropic.Op.mul q14 v q69
     have q71 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q72 := Tropic.Step.zero q14
     have q73 := Tropic.X.NF.sub _ q72 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) _ _ (Tropic.Op.negRow q14 q6) rfl (Tropic.X.NF.atom q14 q6) q71
     let q74 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q60
     have q75 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q74
     have q76 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q22 q75
     have q77 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q68 v) q73 (Tropic.X.NF.atom q14 v) q76
     have q78 := Tropic.X.NF.mul _ v _ q70 _ _ _ (@Eq.refl (NSA.Obj.El q2) q70) (Tropic.X.NF.atom q14 v) q77 q67
     let q84 := Tropic.Op.sub q14 q4 q12
     let q85 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q15
     have q86 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q85
     have q87 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q22 q86
     have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 u v) (Tropic.X.NF.atom q14 u) (Tropic.X.NF.atom q14 v) q87
     have q89 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q90 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q8 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14))
     let q91 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q90
     have q92 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q91
     have q93 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q16 q92
     have q94 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q89 q93 q92
     have q95 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q8 q3) (Tropic.X.NF.atom q14 q8) q88 q94
     have q96 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q17
     have q97 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) u _ _ _ 1 q96
     have q98 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
     have q99 := @Cash.Proof.preB _ (Tropic.X.NF.setup q14) u _ _ _ 1 1 q30
     have q100 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q99 rfl
     have q101 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q90
     have q102 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) u (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q90 q90 1 q101
     have q103 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 (@Eq.refl Bool true)
     let q104 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) u 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14)))
     let q105 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) u 1 q90
     let q106 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q105
     have q107 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q104 q106
     have q108 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q100 q103 q107
     let q109 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q104 q106
     have q110 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q40 q109
     have q111 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q98 q108 q110
     let q112 := Tropic.Op.sub q14 q8 q3
     let q113 := Tropic.Op.mul q14 u q112
     have q114 := Tropic.X.NF.mul _ u _ q113 _ _ _ rfl (Tropic.X.NF.atom q14 u) q95 q111
     have q116 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q97 rfl
     have q117 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
     have q118 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) u _ _ _ 1 q36
     have q119 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 (@Eq.refl Bool true)
     let q120 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) u 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14)))
     let q121 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) u 1 q24
     let q122 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q121
     have q123 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q120 q122
     have q124 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q117 q119 q123
     let q125 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q39
     have q126 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q125 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q120 q122)
     have q127 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q116 q124 q126
     let q128 := Tropic.Op.mul q14 u q50
     have q129 := Tropic.X.NF.mul _ u _ q128 _ _ _ rfl (Tropic.X.NF.atom q14 u) q29 q127
     have q131 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q132 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14))
     have q133 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) u 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q134 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q121 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q135 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q121
     have q136 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q120 q122 q104 q135 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q14)) q133 q134 q132
     have q137 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q136 q131 q132
     let q139 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q104 q135
     have q140 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q46 q139
     have q141 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q39 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q142 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q39
     have q143 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q42 q142
     have q144 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q141 q143
     let q145 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q42 q142
     have q146 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q46 q139) q145
     have q147 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q140 q144 q146
     let q151 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q60
     have q153 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q154 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q18
     have q155 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q71 q154
     have q156 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 v q6) (Tropic.X.NF.atom q14 v) (Tropic.X.NF.atom q14 q6) q155
     let q157 := Tropic.Op.sub q14 v q6
     have q158 := @Iff.mp _ (Tropic.Good q14 true true q157) (Tropic.Op.leSub q14 v q6) (And.right (@And.right _ _ hv))
     have q159 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q71 q89 q132
     have q160 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ v _ _ _ q156 q158) q159
     let q161 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q17
     have q162 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q161
     have q163 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q71 q162
     have q169 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q91
     have q170 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) _ (Tropic.Op.subRow q14 q8 q72) (Tropic.X.NF.atom q14 q8) rfl q169
     have q171 := Tropic.X.D.good _ true q8 false _ _ q170 (Tropic.Op.maxY q14 q3 q72)
     have q172 := Tropic.X.D.donePos _ _ _ _ q171 (Tropic.X.NF.atom q14 q8)
     let q173 := Tropic.Op.mul q14 q6 q8
     have q175 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q6 _ _ _ 1 q101
     have q176 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q175 (@Eq.refl Bool true)
     let q177 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q6 1 q90
     let q178 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q177
     have q179 := Tropic.X.NF.mul q14 q6 q8 q173 q151 q91 q178 (@Eq.refl (NSA.Obj.El q2) q173) (Tropic.X.NF.atom q14 q6) (Tropic.X.NF.atom q14 q8) q176
     have q180 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q177
     have q181 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q180 rfl
     have q183 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q24
     have q184 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) u _ _ _ 1 q183
     have q185 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q184 (@Eq.refl Bool true)
     have q186 := @Cash.Proof.preR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q6 q24 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q24 1 q183
     have q187 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q186 (@Eq.refl Bool true)
     let q188 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q6 1 q24
     let q189 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q188
     have q190 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q189 q135
     have q191 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q187 q185 q190
     let q192 := Tropic.Op.sub q14 q68 u
     let q193 := Tropic.Op.mul q14 q10 q192
     have q194 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q16 q75
     have q195 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q68 u) q73 (Tropic.X.NF.atom q14 u) q194
     have q196 := Tropic.X.NF.mul _ q10 _ q193 _ _ _ (@Eq.refl (NSA.Obj.El q2) q193) (Tropic.X.NF.atom q14 q10) q195 q191
     have q197 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q25
     have q198 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) _ (Tropic.Op.subRow q14 q10 q72) (Tropic.X.NF.atom q14 q10) rfl q197
     have q199 := Tropic.X.D.good _ true q10 false _ _ q198 (Tropic.Op.maxY q14 q9 q72)
     have q200 := Tropic.X.D.donePos _ _ _ _ q199 (Tropic.X.NF.atom q14 q10)
     have q201 := @Iff.mp _ (Tropic.Good q14 true true q192) (Tropic.Op.leSub q14 q68 u) (And.left (@And.right _ _ hu))
     have q202 := Tropic.Step.prod_sign _ _ _ q193 (@Eq.refl (NSA.Obj.El q2) q193) _ _ q200 q201
     have q203 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q121 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q204 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q188 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q205 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q188
     have q206 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q135 q189 q122 q205 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q14)) q203 q204 q132
     have q207 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q84 true _ _ q196 q202) q206
     let q208 := Tropic.Op.mul q14 q10 q157
     have q209 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) v _ _ _ 1 q183
     have q210 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q209 (@Eq.refl Bool true)
     have q211 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q189 q42
     have q212 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q74 q18 q25 q189 q42 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q42 q189) q187 q210 q211
     have q213 := Tropic.X.NF.mul _ q10 _ q208 _ _ _ (@Eq.refl (NSA.Obj.El q2) q208) (Tropic.X.NF.atom q14 q10) q156 q212
     have q214 := Tropic.Step.prod_sign _ _ _ q208 rfl _ _ q200 q158
     have q215 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q216 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q41
     have q217 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q42 q189 q216 q205 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q14)) q215 q204 q132
     have q218 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q84 true _ _ q213 q214) q217
     have q219 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q188 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q220 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q188
     have q221 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q216 q220
     have q222 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q219 q221
     have q223 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q122 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q216 q220)
     have q224 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q222 q223
     let q225 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q177
     have q226 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q225 q220
     let q227 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q225 q220
     have q228 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q216 q227
     have q229 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q226 q228
     have q230 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q122 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q216 q227)
     have q231 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q229 q230
     have q233 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q104
     have q234 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q203 q233
     have q235 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q46 q104
     let q236 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q46 q104
     have q237 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q46 q139 q122 q104 q236 q234 q235
     have q238 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q142
     have q239 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q42 q142 q216 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q142 q215 q238
     have q240 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q142 q227
     let q241 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q142 q227
     have q242 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q216 q227 q145 q142 q241 q239 q240
     have q243 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q236 q241
     have q244 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q237 q242 q243
     have q245 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q31 rfl
     have q246 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q34 rfl
     let q247 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q45
     have q248 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q247 q125
     have q249 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q161 q85 q161 q247 q125 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q247 q125) q245 q246 q248
     have q250 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q125 q120
     have q251 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q161 q85 q85 q125 q120 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q120 q125) q116 q117 q250
     have q252 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q247 q120
     have q253 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q39 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q254 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q247 q120
     let q255 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) q39
     have q256 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q254 q255
     have q257 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q252 q253 q256
     have q258 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q249 q251 q257
     let q259 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q161 q85
     have q260 := Tropic.X.NF.mul q14 q3 q3 q4 q259 q259 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q254 q255) (Tropic.Op.powTwo q14 q3) q88 q88 q258
     have q261 := Tropic.Op.scaleMul q14 2 q6 q7 1 2 rfl (Tropic.Op.castRow q14 2)
     have q262 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q61 rfl
     let q263 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q60
     have q264 := Tropic.X.NF.scale q14 q6 q7 q151 q263 0 2 1 0 rfl q261 (Tropic.X.NF.atom q14 q6) q262
     have q265 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q175 rfl
     have q266 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q6 _ _ _ 1 q36
     have q267 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q266 (@Eq.refl Bool true)
     have q268 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q91 q25 q263 q225 q220 q227 q265 q267 q226
     have q269 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q91 q25
     let q270 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q91 q25
     have q271 := Tropic.X.NF.add q14 q8 q10 q11 q91 q25 q270 rfl (Tropic.X.NF.atom q14 q8) (Tropic.X.NF.atom q14 q10) q269
     have q272 := Tropic.X.NF.mul q14 q7 q11 q12 q263 q270 q227 (@Eq.refl (NSA.Obj.El q2) q12) q264 q271 q268
     have q273 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q255
     have q274 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q177 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q275 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q188 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q276 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q274 q275 q132
     have q277 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q276 q273
     have q278 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q277 q256
     have q279 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q4 q12) q260 q272 q278
     have q280 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q281 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) u 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q282 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q280 q281 q132
     have q283 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q39 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q284 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q177 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q285 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q188 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q286 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q284 q285 q132
     have q287 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q283 q286 q132
     have q288 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q282 q287 q132
     have q293 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q60
     have q294 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) v _ _ _ 1 q293
     have q295 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q294 rfl
     have q296 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) u _ _ _ 1 q293
     have q297 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q296 rfl
     let q298 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) u 1 q60
     let q299 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q298
     have q300 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q299 q178
     have q301 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q297 q176 q300
     let q302 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q64
     let q303 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q178 q299
     have q304 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q302 q303
     have q305 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q295 q301 q304
     let q306 := Tropic.Op.mul q14 q6 q112
     have q307 := Tropic.X.NF.mul _ q6 _ q306 _ _ _ rfl (Tropic.X.NF.atom q14 q6) q95 q305
     have q310 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q109 q302
     have q311 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q40 q303
     let q312 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q302 q109
     have q313 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q312 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q40 q303)
     have q314 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q310 q311 q313
     have q316 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q46 q312
     have q317 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q145 q303
     let q318 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q145 q303
     have q319 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q40 q303 q47 q145 q318 q144 q317
     let q320 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q46 q312
     have q321 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q320 q318
     have q322 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q316 q319 q321
     have q324 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q90
     have q325 := @Cash.Proof.preR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q6 q90 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q90 1 q324
     have q326 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q325 (@Eq.refl Bool true)
     have q327 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) u _ _ _ 1 q324
     have q328 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q327 (@Eq.refl Bool true)
     let q329 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q177
     have q330 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q329 q106
     have q331 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q326 q328 q330
     let q332 := Tropic.Op.sub q14 u q6
     let q333 := Tropic.Op.mul q14 q8 q332
     have q334 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q71 q86
     have q335 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 u q6) (Tropic.X.NF.atom q14 u) (Tropic.X.NF.atom q14 q6) q334
     have q336 := Tropic.X.NF.mul _ q8 _ q333 _ _ _ (@Eq.refl (NSA.Obj.El q2) q333) (Tropic.X.NF.atom q14 q8) q335 q331
     have q337 := @Iff.mp _ (Tropic.Good q14 true true q332) (Tropic.Op.leSub q14 u q6) (And.right (@And.right _ _ hu))
     have q338 := Tropic.Step.prod_sign _ _ _ q333 (@Eq.refl (NSA.Obj.El q2) q333) _ _ q172 q337
     have q339 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q340 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q177 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q341 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q105
     have q342 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q106 q329 q341 q178 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q14)) q339 q340 q132
     have q343 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q84 true _ _ q336 q338) q342
     have q344 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q188
     have q345 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q344 rfl
     have q346 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q266 rfl
     let q347 := Tropic.Op.mul q14 q6 q10
     have q348 := Tropic.X.NF.mul q14 q6 q10 q347 q151 q25 q205 (@Eq.refl (NSA.Obj.El q2) q347) (Tropic.X.NF.atom q14 q6) (Tropic.X.NF.atom q14 q10) q346
     have q351 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q178 q220
     let q352 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q178 q220
     have q353 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q341 q352
     have q354 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q351 q353
     let q355 := Tropic.Op.mul q14 q6 q50
     have q356 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q294 rfl
     have q357 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q296 rfl
     let q358 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q298
     have q359 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q358 q205
     have q360 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q357 q346 q359
     let q361 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q205 q358
     have q362 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q65 q361
     have q363 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q356 q360 q362
     have q364 := Tropic.X.NF.mul _ q6 _ q355 _ _ _ (@Eq.refl (NSA.Obj.El q2) q355) (Tropic.X.NF.atom q14 q6) q29 q363
     let q371 := Tropic.Step.two q14
     have q380 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q381 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q24
     have q383 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q388 := Tropic.Op.mul q14 q10 q69
     have q390 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q209 rfl
     have q391 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q189 q216
     have q392 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q74 q161 q25 q189 q216 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q216 q189) q187 q390 q391
     have q393 := Tropic.X.NF.mul _ q10 _ q388 _ _ _ (@Eq.refl (NSA.Obj.El q2) q388) (Tropic.X.NF.atom q14 q10) q77 q392
     have q395 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q188 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q396 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q358
     have q397 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q205 q358 q189 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q358 q395 q396
     have q398 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q216 q358
     let q399 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q216 q358
     have q400 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q216 q189 q361 q358 q399 q397 q398
     have q401 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q65 q399
     have q402 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q400 q401
     have q403 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q341 q65
     have q404 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q352 q358
     let q405 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q352 q358
     have q406 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q216 q405
     have q407 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q404 q406
     let q408 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q65 q341
     let q409 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q216 q405
     have q410 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q408 q409
     have q411 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q403 q407 q410
     have q413 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q414 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q339 q233
     have q415 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q104
     have q416 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q302 q109 q65 q341 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q104 q104 q413 q414 q415
     have q417 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q46 q312 q408 q104 q236 q416 q235
     have q418 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q177 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q419 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q418 q226
     have q420 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q298 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q421 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q227
     have q422 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q178 q299 q352 q358 q227 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q227 q419 q420 q421
     have q423 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q145 q303 q216 q405 q142 q227 q241 q239 q422 q240
     let q424 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q236 q241
     have q425 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q320 q318 q408 q409 q236 q241 q424 q417 q423 q243
     have q429 := @Iff.mp _ (Tropic.Good q14 true true q69) (Tropic.Op.leSub q14 q68 v) (And.left (@And.right _ _ hv))
     have q432 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
     have q433 := Tropic.X.NF.mul _ v q6 q59 _ _ _ rfl (Tropic.X.NF.atom q14 v) (Tropic.X.NF.atom q14 q6) q432
     have q434 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q435 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q46
     have q436 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q434 q435
     have q438 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
     have q439 := Tropic.X.NF.mul _ v v q55 _ _ _ rfl (Tropic.X.NF.atom q14 v) (Tropic.X.NF.atom q14 v) q438
     have q446 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q34 rfl
     have q447 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) v _ _ _ 1 q101
     have q448 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q447 (@Eq.refl Bool true)
     let q449 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) v 1 q90
     let q450 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q449
     have q451 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q125 q450
     have q452 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q446 q448 q451
     let q453 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q450 q125
     have q454 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q247 q453
     have q455 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q438 q452 q454
     let q456 := Tropic.Op.mul q14 v q112
     have q457 := Tropic.X.NF.mul _ v _ q456 _ _ _ rfl (Tropic.X.NF.atom q14 v) q95 q455
     have q460 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q461 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q449 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q462 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q449
     have q463 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q450 q125 q462 q40 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q14)) q461 q131 q132
     have q464 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q460 q463 q132
     have q467 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q46 q109
     have q468 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q462 q142
     let q469 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q462 q142
     have q470 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q462 q40 q40 q142 q469 q141 q468
     let q471 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q46 q109
     have q472 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q471 q469
     have q473 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q467 q470 q472
     let q475 := Tropic.Op.mul q14 q8 q69
     have q476 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) v _ _ _ 1 q324
     have q477 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q476 (@Eq.refl Bool true)
     have q478 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q329 q462
     let q479 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q462 q329
     have q480 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q74 q161 q91 q329 q462 q479 q326 q477 q478
     have q481 := Tropic.X.NF.mul _ q8 _ q475 _ _ _ (@Eq.refl (NSA.Obj.El q2) q475) (Tropic.X.NF.atom q14 q8) q77 q480
     have q482 := Tropic.Step.prod_sign _ _ _ q475 rfl _ _ q172 q429
     have q483 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q449 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q484 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q462 q329 q450 q178 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2)
       (Tropic.X.NF.setup q14)) q483 q340 q132
     have q485 := Tropic.X.D.negate q14 true q84 q479 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q450 q178) (Tropic.X.D.good _ _ q84 true _ _ q481 q482) q484
     have q492 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q450 q352
     have q493 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q450 q178 q220 q352 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q450 q352) q351 q492
     have q494 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q450 q227
     let q495 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q450 q227
     have q496 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q450 q352 q178 q227 q495 q419 q494
     have q497 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q341 q495
     have q498 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q496 q497
     have q500 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q414 q235
     have q501 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q483 q238
     have q502 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q450 q227 q469 q142 q241 q501 q240
     have q503 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q471 q469 q341 q495 q236 q241 q424 q500 q502 q243
     let q513 := Tropic.Op.sub q14 q8 q72
     have q515 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q516 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q90
     have q518 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q522 := Tropic.X.D.good _ true q112 false _ _ q29 (Tropic.Op.maxX q14 q9 q72)
     have q523 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q85
     have q524 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q383 q523
     have q525 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q161 q85
     have q526 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q161 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q85 q25) q381 q85 q259 q524 q525
     have q528 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q516 q85
     let q529 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q85 q516
     have q530 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q161 q529
     have q531 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q528 q530
     have q533 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q23 q518 q132
     have q534 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q161 q529 q18 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q15) q91)
       (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q22 q533 q132
     let q563 := Tropic.Op.mul q14 v q3
     have q565 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q46 q40
     have q566 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q161 q85 q18 q46 q40 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q46 q40) q32 q35 q565
     have q567 := Tropic.X.NF.mul _ v _ q563 _ _ _ (@Eq.refl (NSA.Obj.El q2) q563) (Tropic.X.NF.atom q14 v) q88 q566
     have q569 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q45
     have q570 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) q569 rfl
     have q571 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q39
     have q572 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q571 rfl
     have q573 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 3, 0⟩) q45) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨3, 0, 0⟩) q39)
     have q574 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q570 q572 q573
     have q575 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q569 rfl
     have q576 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q41
     have q577 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q576 (@Eq.refl Bool true)
     have q578 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q571 rfl
     let q579 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) q41
     have q580 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q579 q255
     have q581 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q577 q578 q580
     let q582 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q45
     have q583 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q582 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q579 q255)
     have q584 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q575 q581 q583
     have q586 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q582 q109
     have q587 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q39 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q588 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q579 q125
     let q589 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q579 q125
     have q590 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q579 q255 q40 q125 q589 q587 q588
     have q591 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q582 q109) q589
     have q592 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q586 q590 q591
     have q594 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q45 (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q595 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q594 q467
     have q596 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q39 (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) rfl
     have q597 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q579 q142
     let q598 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q579 q142
     have q599 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q579 q125 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨3, 0, 0⟩) q39) q142 q598 q596 q597
     have q600 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q471 q598
     have q601 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q595 q599 q600
     let q603 := Tropic.Op.mul q14 q8 q192
     have q604 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q327 rfl
     have q605 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q329 q341
     have q606 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q74 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q15) q91 q329 q341 (@Cash.Proof.node (NSA.Obj.El q2)
       (Tropic.X.NF.setup q14) q341 q329) q326 q604 q605
     have q607 := Tropic.X.NF.mul _ q8 _ q603 _ _ _ (@Eq.refl (NSA.Obj.El q2) q603) (Tropic.X.NF.atom q14 q8) q195 q606
     have q608 := Tropic.Step.prod_sign _ _ _ q603 rfl _ _ q172 q201
     have q609 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q105
     have q610 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q609 (@Eq.refl Bool true)
     have q611 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q180 rfl
     have q612 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 1⟩) q105) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 1⟩) q177)
     have q613 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q610 q611 q612
     have q614 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q84 true _ _ q607 q608) q613
     have q615 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 3, 1⟩) (⟨1, 0, 0⟩) (⟨0, 3, 1⟩) q609 rfl
     have q616 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 3, 1⟩) (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) q180 rfl
     let q617 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 3, 1⟩) q105
     let q618 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨3, 0, 1⟩) q177
     have q619 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q617 q618
     have q620 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q615 q616 q619
     have q621 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q84 true _ _ q336 q338) q620
     have q622 := Tropic.Step.prod_sign _ _ _ q388 rfl _ _ q200 q429
     have q623 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q576 rfl
     have q624 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q344 rfl
     let q625 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q41
     have q626 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q625 q220
     have q627 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q623 q624 q626
     have q628 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q84 true _ _ q393 q622) q627
     have q629 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q618 q220
     let q630 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q618 q220
     have q631 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q625 q630
     have q632 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q629 q631
     have q633 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q617 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q625 q630)
     have q634 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q632 q633
     have q635 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q105 (⟨1, 0, 1⟩) (⟨0, 3, 1⟩) (⟨0, 1, 0⟩) rfl
     have q636 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q625 q227
     have q637 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q177 (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) (⟨2, 0, 0⟩) rfl
     have q638 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q637 q226
     have q639 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q638 q636
     let q640 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q625 q227
     have q641 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q341 q640
     have q642 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q635 q639 q641
     have q643 := Tropic.X.D.plus _ _ _ _ _ _ q614 (Tropic.X.D.plus _ _ _ _ _ _ q621 q628 q634) q642
     have q644 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q41 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q645 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q579 q142 q625 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q142 q644 q238
     have q646 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q625 q227 q598 q142 q241 q645 q240
     have q647 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q471 q598 q341 q640 q236 q241 q424 q500 q646 q243
     have q685 := fun (q1 : ¬q4 ≤ q12) => have q555 := (fun (q54 : ¬Tropic.Good q14 false false q55) => have q370 := (fun (q369 : Tropic.Good q14 false false v) => q54 (Tropic.Step.prod_left q14 v v q55 rfl q369) :); have q428 := (fun
       (q80 : ¬Tropic.Good q14 true true v) => have q82 := (fun (q81 : ¬Tropic.Good q14 true false v) => q80 (Tropic.Step.sign_cover _ _ q81) :); have q83 := (Tropic.Step.prod_sign _ _ q50 q51 rfl _ false (Classical.byContradiction q82)
       (Tropic.Op.maxX q14 q9 q72) :); have q166 := (fun (q150 : ¬Tropic.Promo q14 true v q6) => have q152 := (Tropic.X.D.lack q14 v true q6 q151 (Tropic.X.NF.atom q14 q6) q150 :); have q164 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q152 q153) q160 q163 :); have q165 := (Tropic.X.D.doneNeg _ _ _ _ _ q164 (Tropic.X.NF.atom q14 v) q22 :); (q80 q165 :) :); have q168 := (fun (q149 : ¬Tropic.Good q14 true false q6) =>
       Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q166) (Tropic.Step.sign_cover _ _ q149) :); have q174 := (Tropic.Step.prod_sign _ _ _ q173 rfl _ _ (Classical.byContradiction q168) q172 :);
       have q182 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q84 false _ _ q179 q174) q181 :); have q232 := (Tropic.X.D.plus _ _ _ _ _ _ q182 (Tropic.X.D.plus _ _ _ _ _ _ q207 q218 q224) q231 :); have q291 := (fun
       (q115 : ¬Tropic.Good q14 true false u) => have q130 := (Tropic.Step.prod_sign q14 u q50 q128 rfl true false (Tropic.Step.sign_cover _ _ q115) (Tropic.Op.maxX q14 q9 q72) :); have q138 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.good _ _ q84 true _ _ q129 q130) q137 :); have q148 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q84 false _ _ q52 q83) q138 q147 :); have q289 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q148 q232 q244) q279 q288 :); have q290 := (@Iff.mpr _ (Tropic.Good q14 true true q84) (Tropic.Op.leSub q14 q4 q12) q289 :); (q1 q290 :) :); have q292 := (Tropic.Step.prod_sign _ _ q112 q113 rfl _ false
       (Classical.byContradiction q291) (Tropic.Op.maxX q14 q3 q72) :); have q308 := (Tropic.Step.prod_sign _ _ q112 q306 rfl _ false (Classical.byContradiction q168) (Tropic.Op.maxX q14 q3 q72) :);
       have q309 := (Tropic.X.D.good q14 true q84 false q306 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q302 q303) q307 q308 :); have q315 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.good _ _ q84 false _ _ q114 q292) q309 q314 :); have q323 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q84 false _ _ q52 q83) q315 q322 :); have q349 := (Tropic.Step.prod_sign _ _ _ q347 rfl _ _
       (Classical.byContradiction q168) q200 :); have q350 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q84 false _ _ q348 q349) q345 :); have q365 := (Tropic.Step.prod_sign _ _ q50 q355 rfl _ false
       (Classical.byContradiction q168) (Tropic.Op.maxX q14 q9 q72) :); have q366 := (Tropic.X.D.good q14 true q84 false q355 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q65 q361) q364 q365 :);
       have q368 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q166) :); have q378 := (fun (q372 : Tropic.Good q14 false false q50) => have q373 := (Tropic.Step.prod_sign _ _ _ q128 rfl _ _ (Classical.byContradiction q291)
       (Tropic.Step.of_zero _ _ true q372) :); have q374 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q84 true _ _ q129 q373) q137 :); have q375 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.good _ _ q84 false _ _ q52 q83) q374 q147 :); have q376 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q375 q232 q244) q279 q288 :); have q377 := (@Iff.mpr _ (Tropic.Good q14 true true q84)
       (Tropic.Op.leSub q14 q4 q12) q376 :); (q1 q377 :) :); have q379 := (Tropic.Step.of_zero _ (Tropic.Op.sub q14 q10 q72) true (Tropic.Op.maxComp q14 q9 q72 q378) :); have q382 := (Tropic.X.D.negate q14 true q10 q25 q381
       (Tropic.X.D.good _ _ q10 _ _ _ q198 q379) q380 :); have q384 := (Tropic.X.D.doneNeg q14 true q10 q381 q25 q382 (Tropic.X.NF.atom q14 q10) q383 :); have q385 := (Tropic.Step.prod_sign _ _ _ q347 rfl _ _
       (Classical.byContradiction q168) q384 :); have q387 := (fun (q367 : ¬Tropic.Good q14 false false q10) => Tropic.Step.prod_nz q14 q6 q10 q347 (@Eq.refl (NSA.Obj.El q2) q347) (Tropic.Step.cmp_link _ q371 _ _ q368 q370) q367
       (Tropic.Step.sign_zero _ _ q349 q385) :); have q389 := (Tropic.Step.prod_left q14 q10 q69 q388 rfl (Classical.byContradiction q387) :); have q394 := (Tropic.X.D.good _ _ q84 _ _ _ q393 (Tropic.Step.of_zero _ _ false q389) :);
       have q412 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q343 q350 q354) (Tropic.X.D.plus _ _ _ _ _ _ q366 q394 q402) q411 :); have q426 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q323 q412 q425) q279 q288 :); have q427 := (@Iff.mpr _ (Tropic.Good q14 true true q84) (Tropic.Op.leSub q14 q4 q12) q426 :); (q1 q427 :) :); have q430 := (Tropic.Step.prod_sign _ _ _ q70 (@Eq.refl
       (NSA.Obj.El q2) q70) _ _ (Classical.byContradiction q428) q429 :); have q431 := (fun (q79 : Tropic.Promo q14 false q55 q70) => Tropic.Step.promo_sign _ _ _ _ q79 q430 :); have q441 := (fun (q58 : ¬Tropic.Promo q14 false q55 q59) =>
       have q437 := (Tropic.X.D.plus q14 true q55 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q46 q65) q302 q46 (Tropic.X.D.lack _ _ _ _ _ q78 q431) (Tropic.X.D.lack q14 q55 false q59 q302 q433 q58) q436 :);
       have q440 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q14 v q55 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q437 q439 q280) :); (q54 q440 :) :); have q442 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q441) :);
       have q444 := (fun (q57 : Tropic.Good q14 false false q6) => Tropic.Step.cmp_link _ q371 _ _ q442 q54 (Tropic.Step.prod_right q14 v q6 q59 rfl q57) :); have q458 := (Tropic.Step.prod_sign _ _ q112 q456 rfl _ false
       (Classical.byContradiction q428) (Tropic.Op.maxX q14 q3 q72) :); have q459 := (Tropic.X.D.good q14 true q84 true q456 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q247 q453) q457 q458 :); have q489 := (fun
       (q486 : ¬Tropic.Good q14 true false q6) => have q487 := (Tropic.Step.prod_sign _ _ q6 q59 rfl _ true (Classical.byContradiction q428) (Tropic.Step.sign_cover _ _ q486) :); (Tropic.Step.promo_sign _ _ _ _
       (Classical.byContradiction q441) q487 :) :); have q490 := (Tropic.Step.prod_sign _ _ _ q347 rfl _ _ (Classical.byContradiction q489) q200 :); have q491 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
       (Tropic.X.D.good _ _ q84 false _ _ q348 q490) q345 :); have q499 := (Tropic.X.D.plus _ _ _ _ _ _ q343 (Tropic.X.D.plus _ _ _ _ _ _ q485 q491 q493) q498 :); have q506 := (fun (q465 : Tropic.Good q14 true false u) =>
       have q466 := (Tropic.Step.prod_sign _ _ q112 q113 rfl _ false q465 (Tropic.Op.maxX q14 q3 q72) :); have q474 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q459 q464)
       (Tropic.X.D.good _ _ q84 false _ _ q114 q466) q473 :); have q504 := (Tropic.X.D.plus q14 true q84 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q471 q469) (@Cash.Proof.node (NSA.Obj.El q2)
       (Tropic.X.NF.setup q14) q341 q495) q424 q474 q499 q503 :); have q505 := (@Iff.mpr _ (Tropic.Good q14 true true q84) (Tropic.Op.leSub q14 q4 q12) (Tropic.X.D.doneNeg _ _ _ _ _ q504 q279 q288) :); (q1 q505 :) :); have q512 := (fun
       (q507 : Tropic.Good q14 false false q112) => have q508 := (Tropic.Step.prod_sign _ u _ q113 rfl true _ (Tropic.Step.sign_cover _ _ q506) (Tropic.Step.of_zero _ _ true q507) :); have q509 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q459 q464) (Tropic.X.D.good _ _ q84 false _ _ q114 q508) q473 :); have q510 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q509 q499 q503) q279 q288 :); have q511 := (@Iff.mpr _
       (Tropic.Good q14 true true q84) (Tropic.Op.leSub q14 q4 q12) q510 :); (q1 q511 :) :); have q514 := (Tropic.Step.of_zero _ q513 true (Tropic.Op.maxComp q14 q3 q72 q512) :); have q517 := (Tropic.X.D.negate q14 true q8 q91 q516
       (Tropic.X.D.good _ _ q8 _ _ _ q170 q514) q515 :); have q519 := (Tropic.X.D.doneNeg q14 true q8 q516 q91 q517 (Tropic.X.NF.atom q14 q8) q518 :); have q520 := (Tropic.X.D.good _ _ q112 _ _ q91 (Tropic.X.NF.atom q14 q8) q519 :);
       have q539 := (fun (q445 : ¬Tropic.Cmp q14 q371 q112 q10) => have q521 := (Tropic.X.D.small q14 true q112 true q10 q25 (Tropic.X.NF.atom q14 q10) q445 :); have q527 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q521 q380) q522 q526 :); have q532 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q520 q515) q527 q531 :); have q535 := (Tropic.Step.prod_sign _ u _ q113 rfl true _
       (Tropic.Step.sign_cover _ _ q506) (Tropic.X.D.doneNeg _ _ _ _ _ q532 q95 q534) :); have q536 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q459 q464) (Tropic.X.D.good _ _ q84 false _ _ q114 q535) q473 :);
       have q537 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q536 q499 q503) q279 q288 :); have q538 := (@Iff.mpr _ (Tropic.Good q14 true true q84) (Tropic.Op.leSub q14 q4 q12) q537 :); (q1 q538 :) :);
       have q540 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q539) q512 :); have q545 := (fun (q56 : ¬Tropic.Good q14 false false q50) => have q541 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q14 _ q10 _ _ q25 q198
       (@Tropic.Step.of_zero q14 _ _ (@Tropic.Op.maxComp q14 q9 q72 q56))) q380 :); have q542 := (Tropic.X.D.doneNeg _ _ _ _ _ q541 (Tropic.X.NF.atom q14 q10) q383 :); have q543 := (Tropic.Step.prod_sign _ _ _ q347 rfl _ _
       (Classical.byContradiction q489) q542 :); (Tropic.Step.prod_nz q14 q6 q10 q347 (@Eq.refl (NSA.Obj.El q2) q347) q444 q540 (Tropic.Step.sign_zero _ _ q490 q543) :) :); have q546 := (Tropic.Step.prod_right _ v _ q51 rfl
       (Classical.byContradiction q545) :); have q547 := (Tropic.X.D.good _ _ q84 _ _ _ q52 (Tropic.Step.of_zero _ _ false q546) :); have q548 := (Tropic.Step.prod_sign q14 u q50 q128 rfl true false (Tropic.Step.sign_cover _ _ q506)
       (Tropic.Op.maxX q14 q9 q72) :); have q549 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q84 true _ _ q129 q548) q137 :); have q550 := (Tropic.Step.prod_sign _ _ _ q173 rfl _ _ (Classical.byContradiction q489) q172 :);
       have q551 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q84 false _ _ q179 q550) q181 :); have q552 := (Tropic.X.D.plus _ _ _ _ _ _ q551 (Tropic.X.D.plus _ _ _ _ _ _ q207 q218 q224) q231 :);
       have q553 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q547 q549 q147) q552 q244 :); have q554 := (@Iff.mpr _ (Tropic.Good q14 true true q84) (Tropic.Op.leSub q14 q4 q12)
       (Tropic.X.D.doneNeg _ _ _ _ _ q553 q279 q288) :); (q1 q554 :) :); have q557 := (fun (q53 : ¬Tropic.Good q14 false false v) => Tropic.Step.prod_nz q14 v v q55 (@Eq.refl (NSA.Obj.El q2) q55) q53 q53 (Classical.byContradiction q555) :);
       have q558 := (Tropic.Step.prod_left q14 v q50 q51 rfl (Classical.byContradiction q557) :); have q559 := (Tropic.X.D.good _ _ q84 _ _ _ q52 (Tropic.Step.of_zero _ _ false q558) :); have q564 := (Tropic.Step.prod_left q14 v q3 q563 rfl
       (Classical.byContradiction q557) :); have q568 := (Tropic.X.D.good _ _ q84 _ _ _ q567 (Tropic.Step.of_zero _ _ false q564) :); have q585 := (Tropic.X.D.good _ _ q84 _ _ _ q52 (Tropic.Step.of_zero _ _ true q558) :); have q650 := (fun
       (q562 : ¬Tropic.Promo q14 false q84 q113) => have q593 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q585 q584) (Tropic.X.D.lack _ _ _ _ _ q114 q562) q592 :); have q602 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.scale _ _ _ _ _ _ _ _ q568 q574) q593 q601 :); have q648 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q602 q643 q647) q279 q288 :); have q649 := (@Iff.mpr _ (Tropic.Good q14 true true q84)
       (Tropic.Op.leSub q14 q4 q12) q648 :); (q1 q649 :) :); have q651 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q650) :); have q654 := (fun (q652 : Tropic.Good q14 false false q84) => have q653 := (@Iff.mpr _
       (Tropic.Good q14 true true q84) (Tropic.Op.leSub q14 q4 q12) (Tropic.Step.of_zero _ _ true q652) :); (q1 q653 :) :); have q660 := (fun (q658 : Tropic.Good q14 false false q112) => Tropic.Step.cmp_link _ q371 _ _ q651 q654
       (Tropic.Step.prod_right _ u _ q113 rfl q658) :); have q661 := (Tropic.Step.of_zero _ q513 true (Tropic.Op.maxComp q14 q3 q72 q660) :); have q662 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q8 _ _ _ q170 q661) q515 :);
       have q663 := (Tropic.X.D.doneNeg _ _ _ _ _ q662 (Tropic.X.NF.atom q14 q8) q518 :); have q664 := (Tropic.Step.prod_right q14 q6 q8 q173 rfl (Tropic.Step.sign_zero _ _ q172 q663) :); have q665 := (Tropic.X.D.good _ _ q84 _ _ _ q179
       (Tropic.Step.of_zero _ _ false q664) :); have q666 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q665 q181) (Tropic.X.D.plus _ _ _ _ _ _ q207 q218 q224) q231 :); have q669 := (fun
       (q655 : ¬Tropic.Good q14 true false u) => have q656 := (Tropic.Step.prod_sign q14 u q50 q128 rfl true false (Tropic.Step.sign_cover _ _ q655) (Tropic.Op.maxX q14 q9 q72) :); have q657 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.good _ _ q84 true _ _ q129 q656) q137 :); have q667 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q559 q657 q147) q666 q244 :); have q668 := (@Iff.mpr _ (Tropic.Good q14 true true q84)
       (Tropic.Op.leSub q14 q4 q12) (Tropic.X.D.doneNeg _ _ _ _ _ q667 q279 q288) :); (q1 q668 :) :); have q670 := (Tropic.Step.prod_sign _ _ q112 q113 rfl _ false (Classical.byContradiction q669) (Tropic.Op.maxX q14 q3 q72) :);
       have q671 := (Tropic.X.D.good _ _ q112 _ _ q91 (Tropic.X.NF.atom q14 q8) q663 :); have q675 := (fun (q561 : ¬Tropic.Cmp q14 q371 q112 q10) => have q672 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q671 q515)
       (@Tropic.X.D.plus q14 _ q112 q381 _ q259 (@Tropic.X.D.negate q14 _ q112 q25 q381 (@Tropic.X.D.small q14 _ q112 _ q10 q25 (Tropic.X.NF.atom q14 q10) q561) q380) q522 q526) q531 :);
       have q673 := (Tropic.Step.prod_sign _ _ _ q113 rfl _ _ (Classical.byContradiction q669) (Tropic.X.D.doneNeg _ _ _ _ _ q672 q95 q534) :); (Tropic.Step.cmp_link _ q371 _ _ q651 q654 (Tropic.Step.sign_zero _ _ q670 q673) :) :);
       have q679 := (fun (q560 : ¬Tropic.Good q14 false false q50) => have q676 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q14 _ q10 _ _ q25 q198 (@Tropic.Step.of_zero q14 _ _ (@Tropic.Op.maxComp q14 q9 q72 q560))) q380 :);
       have q677 := (Tropic.X.D.doneNeg _ _ _ _ _ q676 (Tropic.X.NF.atom q14 q10) q383 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q675) q660 (Tropic.Step.sign_zero _ _ q200 q677) :) :);
       have q680 := (Tropic.Step.prod_right _ u _ q128 rfl (Classical.byContradiction q679) :); have q681 := (Tropic.X.D.good _ _ q84 _ _ _ q129 (Tropic.Step.of_zero _ _ true q680) :); have q682 := (Tropic.X.D.plus _ _ _ _ _ _ q559
       (Tropic.X.D.negate _ _ _ _ _ q681 q137) q147 :); have q683 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q682 q666 q244) q279 q288 :); have q684 := (@Iff.mpr _ (Tropic.Good q14 true true q84)
       (Tropic.Op.leSub q14 q4 q12) q683 :); (q1 q684 :)
     exact Classical.byContradiction q685)
  have t : G.res r ≼ₐ[p] 1 := R.R_tame
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := over X Y + over Y X
   have q7 := Tropic.Op.subRow q4 (over X Y) (Tropic.Step.zero q4)
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q9 := @mod G p R
   let q10 := 2 * Scale.res' G (hintCast r) q9
   let q11 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => over Y X - 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => d2 X Y)) (Tropic.fork q4 3 (fun h => Scale.res G
                                      (hintCast r)) (Tropic.fork q4 4 (fun h => q10) fun h => q6))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q10 * q6) (Tropic.fork q4 7 (fun h => over X Y) fun h => over Y X)) (Tropic.fork q4 9
     (fun h => over X Y - 0) (Tropic.fork q4 10 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 (d2 X Y) (q10 * q6)))) }
   have q12 := Tropic.spot_intro q4 q11 9 (over X Y - 0) 17 rfl rfl
   have q13 := Tropic.spot_intro q4 q11 10 (Tropic.Step.zero q4) 17 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ (Tropic.spot_intro q4 q11 7 (over X Y) 17 rfl rfl) q7
   have q15 := Tropic.spot_intro q4 q11 0 (over Y X - 0) 17 rfl rfl
   have q16 := Tropic.Op.subRow q4 (over Y X) (Tropic.Step.zero q4)
   have q17 := Tropic.Lin.radd _ _ _ _ q15 _ _ q13 _ _ (Tropic.spot_intro q4 q11 8 (over Y X) 17 rfl rfl) q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzNeg _ _ _ q17)
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 7 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 8 _ 17 rfl rfl) q6 _ (@Tropic.spot_intro q4 _ 5 q6 17 rfl rfl) rfl)) _ q18
   have q20 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Lin.ofGood _ _ false q6 false _ _ q13 rfl) 2
   have q21 := Tropic.Lin.ofZero _ _ false q6 _ q19
   have q23 := Tropic.spot_intro q4 q11 1 (Tropic.Step.one q4) 17 rfl rfl
   have q27 := Tropic.spot_intro q4 q11 11 (Tropic.Op.sub q4 (d2 X Y) (q10 * q6)) 17 rfl rfl
   have q28 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (d2 X Y) (q10 * q6))) (@Tropic.Op.leSub q4 _ _) z
   have q29 := Tropic.Lin.ofGood q4 q11 true (d2 X Y) true (Tropic.Op.sub q4 (d2 X Y) (q10 * q6)) (Tropic.Pack.spot (Nat.pow 17 11)) q27 q28
   have q35 := @Iff.mp _ (¬Tropic.Cmp q4 p (Tropic.Step.one q4) (over Y X - 0)) (@Iff.refl _) b
   have q45 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q23)
   have q47 := Tropic.spot_intro q4 q11 3 (Scale.res G (hintCast r)) 17 rfl rfl
   have q49 := Tropic.Op.scaleMul q4 2 (Scale.res G (hintCast r)) q10 1 2 rfl (Tropic.Op.castRow q4 2)
   have q50 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q11 4 q10 17 rfl rfl) _ _ q47 _ _ q49
   have q51 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzNeg _ _ _ q50)
   have q60 := Tropic.Mag.ofUnit _ _ p _ q45
   have q74 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))))) 17 rfl rfl
   have q76 := fun (q1 : ¬Near p X Y) => have q34 := (fun (q33 : ¬Tropic.Cmp q4 p (Tropic.Step.one q4) (d2 X Y)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q38 := (fun (q32 : Tropic.Good q4 true true (d2 X Y)) =>
     have q36 := (Tropic.Step.sign_zero q4 (d2 X Y) (@d2_nonneg G κ C E X Y) q32 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35) q36 :) :); have q40 := (fun (q25 : ¬Tropic.Promo q4 true
     (d2 X Y) (q10 * q6)) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q11 6 _ 17 rfl rfl) q25 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q26 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 11))) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ _ _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 11 _ 17 rfl rfl) _ _
     (@Tropic.spot_intro q4 q11 6 _ 17 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 (d2 X Y) 17 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q30 :); (Tropic.Lin.finish q4 q11 true (d2 X Y) true (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.spot_intro q4 q11 2 (d2 X Y) 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))))) q31 0 (@Tropic.checked q4 q11 _ 17 rfl rfl) q38 :) :); have q41 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q40) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q35) :); have q44 := (fun (q24 : Tropic.Good q4 false false q6) =>
     Tropic.Step.cmp_link _ q5 _ _ q41 q42 (@Tropic.Step.prod_right q4 q10 q6 _ rfl q24) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q4 q11 2 (d2 X Y) 17 rfl rfl) (Classical.byContradiction q34)
     (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.rootMark q4 p) :); have q55 := (fun (q53 : Tropic.Good q4 false false q10) => Tropic.Step.cmp_link _ q5 _ _ q41 q42 (@Tropic.Step.prod_left q4 q10 q6 _ rfl q53) :); have q57 := (fun
     (q48 : ¬Tropic.Cmp q4 q5 q10 (Scale.res G (hintCast r))) => have q52 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q47 q48) 2 :);
     (Tropic.Lin.finish q4 q11 false q10 true (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro q4 q11 4 q10 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 4)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 3)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) 2)) (Tropic.Lin.plus _ _ _ _ _ q51 _ q52) 0
     (@Tropic.checked q4 q11 _ 17 rfl rfl) q55 :) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q55 :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ q23 t q58 (Tropic.Mag.rootMark q4 p) :);
     have q61 := (Tropic.Mag.plus _ _ _ _ q46 _ q59 :); have q62 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q11 p _ (@Tropic.Mag.ofMul q4 q11 q10 _ (Tropic.spot_intro q4 q11 4 q10 17 rfl rfl) q6 _
     (@Tropic.spot_intro q4 q11 5 q6 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 6 _ 17 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q5 _ _ q41 q42))) _ (@Tropic.Mag.weak q4 q11 p q5 _ _ (Tropic.spot_intro q4 q11 2 (d2 X Y) 17 rfl rfl) _ _
     (@Tropic.spot_intro q4 q11 6 _ 17 rfl rfl) q41 q42 (@Tropic.Mag.twoMark q4 p)) :); have q66 := (fun (q22 : Tropic.Cmp q4 q5 q6 (over X Y - 0)) => have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.plus q4 q11 p _
     (@Tropic.Mag.weak q4 q11 p q5 q10 _ (Tropic.spot_intro q4 q11 4 q10 17 rfl rfl) _ _ q47 (Classical.byContradiction q57) q55 (@Tropic.Mag.twoMark q4 p)) _ (@Tropic.Mag.weak q4 q11 p q5 q6 _
     (@Tropic.spot_intro q4 q11 5 q6 17 rfl rfl) _ _ q12 q22 q44 (@Tropic.Mag.twoMark q4 p))) :); have q64 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q60 _ q61) _ q63 :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q23
     (@Iff.mp _ _ (@Iff.refl _) a) (Tropic.Step.cmp_link _ _ _ _ q22 q44) _ q64 (@Tropic.checked q4 q11 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :); have q70 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (over Y X - 0)) =>
     have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q66) (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q15 q2) :);
     have q68 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q21 _ q20) _ q67 :); (Tropic.Lin.finish q4 q11 false q6 false (Tropic.Pack.spot (Nat.pow 17 5)) (@Tropic.spot_intro q4 _ 5 q6 17 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 10)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 0)))) q68 0 (@Tropic.checked q4 q11 _ 17 rfl rfl) q44 :) :); have q71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) q44 :); have q72 := (Tropic.Mag.plus _ _ _ _ q62 _
     (@Tropic.Mag.plus q4 q11 p _ (@Tropic.Mag.weak q4 q11 p q5 q10 _ (Tropic.spot_intro q4 q11 4 q10 17 rfl rfl) _ _ q47 (Classical.byContradiction q57) q55 (@Tropic.Mag.twoMark q4 p)) _ (@Tropic.Mag.weak q4 q11 p q5 q6 _
     (@Tropic.spot_intro q4 q11 5 q6 17 rfl rfl) _ _ q15 (Classical.byContradiction q70) q44 (@Tropic.Mag.twoMark q4 p))) :); have q73 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q60 _ q61) _ q72 :);
     have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q23 q35 q71 _ q73 q74 :); (Tropic.Mag.finish _ _ q75 :)
   exact Classical.byContradiction q76)

theorem near_of_high (x : X.Whole p) (y : Y.Whole p)
    (e : ∀ i, X.high p i = Y.high p i) : X ≈ᵣ[p] Y :=
  near_of_over x y (over_of_le x y (fun i => (e i).le)) (over_of_le y x (fun i => (e i).ge))

end Ray
end OAI.NumberTheory.RankCircuits.XTR.Lab
