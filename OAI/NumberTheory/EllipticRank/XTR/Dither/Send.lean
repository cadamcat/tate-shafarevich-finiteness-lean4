-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Sector
public import OAI.NumberTheory.EllipticRank.XTR.Dither.Rank

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {t : Tilt G}

variable {W : C.Obj} (f : V ⟶ₕ W) (s : V.Sector)

/-- Feed a cut through f and back, down to a fixed pad sector. -/
def send (U : V.Sub) : s.obj.Sub :=
  s.down (f.preimage (f.image U))

theorem legal_send : Legal (@send G κ C) := by unfold send; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app
                                                 (Plot.app (Sector.legal_down J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
                                                 (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (Plot.app (Plot.app
  (Plot.app (Hom.legal_preimage J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4)
  (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4)
  (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) ‹Plot x_4›))

theorem send_mono : Monotone (send f s) :=
  fun _ _ h => s.down_mono (f.preimage_mono (f.image_mono h))

theorem cost_bounds (U : V.Sub) :
    (U ⊓ f.ker).dim ≤ cost f U ∧ W.dim - (f.image U).dim ≤ cost f U ∧
      |U.dim - W.dim| ≤ cost f U := by
  unfold cost
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := dim W - Sub.dim (Hom.image f U)
   let q3 := Sub.dim U - Sub.dim (Hom.image f U) + q2
   let q4 := Sub.dim U - dim W
   let q5 := |q4|
   have q6 := @Scale.instIsStrictOrderedRingR G
   let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
   let q8 := Tropic.Op.neg q7 q4
   let q9 := Tropic.Op.sub q7 q5 q3
   let q10 := Tropic.Op.sub q7 (Sub.dim (U ⊓ Hom.ker f)) q3
   let q11 := Tropic.Op.sub q7 q2 q3
   let q12 : (Tropic.Basis q7) := { base := 43, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Sub.dim U - Sub.dim (Hom.image f U)) fun h => Sub.dim (Hom.image f U)) (Tropic.fork q7 2 (fun h =>
                                      Sub.dim U) (Tropic.fork q7 3 (fun h => q2) fun h => dim W))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q3) fun h => q4) (Tropic.fork q7 7 (fun h => q8) (Tropic.fork q7 8 (fun h =>
                                      Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 q5 q8)))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q5) fun h => q9) (Tropic.fork q7 12 (fun h => Tropic.Op.sub q7 (Sub.dim
     (Hom.image f U)) (Sub.dim U)) (Tropic.fork q7 13 (fun h => q10) fun h => Sub.dim (U ⊓ Hom.ker f)))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 q5 q4) fun h => Sub.dim (U ⊓ Hom.ker f) + Sub.dim (Hom.image f U))
     (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 (Sub.dim (U ⊓ Hom.ker f) + Sub.dim (Hom.image f U)) (Sub.dim U)) (Tropic.fork q7 18 (fun h => Tropic.Op.sub q7 (Sub.dim (Hom.image f U)) (dim W)) fun h => q11)))) }
   have q13 := Tropic.spot_intro q7 q12 0 (Sub.dim U - Sub.dim (Hom.image f U)) 43 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q7 q12 3 q2 43 rfl rfl) _ _ (Tropic.spot_intro q7 q12 5 q3 43 rfl rfl) (@Eq.refl (Scale.R G) q3)
   have q15 := Tropic.spot_intro q7 q12 2 (Sub.dim U) 43 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 6 q4 43 rfl rfl) _ _ (Tropic.spot_intro q7 q12 4 (dim W) 43 rfl rfl) _ _ q15 (Tropic.Op.subRow q7 (Sub.dim U) (dim W))
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q16
   have q18 := Tropic.spot_intro q7 q12 1 (Sub.dim (Hom.image f U)) 43 rfl rfl
   have q19 := Tropic.Op.subRow q7 (Sub.dim U) (Sub.dim (Hom.image f U))
   have q20 := Tropic.Op.subRow q7 (dim W) (Sub.dim (Hom.image f U))
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 3 q2 43 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q7 q12 4 (dim W) 43 rfl rfl) q20
   have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q18 _ _ q15 q19) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q8 _ (@Tropic.spot_intro q7 q12 7 q8 43 rfl rfl) q4 _ (Tropic.spot_intro q7 q12 6 q4 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 8 _ 43 rfl rfl)
     (@Tropic.Op.negRow q7 q4))) _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 9 _ 43 rfl rfl) q8 _ (@Tropic.spot_intro q7 q12 7 q8 43 rfl rfl) q5 _ (@Tropic.spot_intro q7 q12 10 q5 43 rfl rfl) (@Tropic.Op.subRow q7 q5 q8))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q9 _ (@Tropic.spot_intro q7 q12 11 q9 43 rfl rfl) q3 _ (Tropic.spot_intro q7 q12 5 q3 43 rfl rfl) q5 _ (@Tropic.spot_intro q7 q12 10 q5 43 rfl rfl)
     (@Tropic.Op.subRow q7 q5 q3))) _ (@Tropic.Lin.rzTimes q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 12 _ 43 rfl rfl) _ _ q15 _ _ q18 (@Tropic.Op.subRow q7 _ _)) 2)
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q17) _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
   have q26 := Tropic.spot_intro q7 q12 8 (Tropic.Step.zero q7) 43 rfl rfl
   have q27 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) (Tropic.Step.zero q7))
   have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q26 q27)
   have q30 := Tropic.Lin.rzPlus _ _ _ q14 _ (@Tropic.Lin.rzTimes q7 q12 _ (@Tropic.Lin.radd q7 q12 q10 _ (@Tropic.spot_intro q7 q12 13 q10 43 rfl rfl) q3 _ (Tropic.spot_intro q7 q12 5 q3 43 rfl rfl) _ _
     (@Tropic.spot_intro q7 q12 14 _ 43 rfl rfl) (@Tropic.Op.subRow q7 _ q3)) 2)
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q12 _ (@Tropic.Lin.rzNeg q7 q12 _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q18 _ _ q15 q19)) _ (@Tropic.Lin.rzNeg q7 q12 _ q21)) _ q30
   have q32 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 17 _ 43 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q7 q12 16 _ 43 rfl rfl) (@Tropic.Op.subRow q7 _ _))) 2
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 14 _ 43 rfl rfl) _ _ q18 _ _ (@Tropic.spot_intro q7 q12 16 _ 43 rfl rfl) rfl) 2) _ q32
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q9 _ (Tropic.spot_intro q7 q12 11 q9 43 rfl rfl) q3 _ (Tropic.spot_intro q7 q12 5 q3 43 rfl rfl) q5 _ (@Tropic.spot_intro q7 q12 10 q5 43 rfl rfl)
     (@Tropic.Op.subRow q7 q5 q3))) _ q33
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q12 _ (@Tropic.Lin.rzNeg q7 q12 _ q16) _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 15 _ 43 rfl rfl) q4 _ (Tropic.spot_intro q7 q12 6 q4 43 rfl rfl) q5 _
     (@Tropic.spot_intro q7 q12 10 q5 43 rfl rfl) (@Tropic.Op.subRow q7 q5 q4))) _ q34
   have q36 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q35)
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q10 _ (Tropic.spot_intro q7 q12 13 q10 43 rfl rfl) q3 _ (Tropic.spot_intro q7 q12 5 q3 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 14 _ 43 rfl rfl)
     (@Tropic.Op.subRow q7 _ q3))) _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 14 _ 43 rfl rfl) _ _ q18 _ _ (@Tropic.spot_intro q7 q12 16 _ 43 rfl rfl) rfl))
   have q39 := Tropic.Lin.rzPlus _ _ _ q38 _ (@Tropic.Lin.rzPlus q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 17 _ 43 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q7 q12 16 _ 43 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _
     (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 18 _ 43 rfl rfl) _ _ (Tropic.spot_intro q7 q12 4 (dim W) 43 rfl rfl) _ _ q18 (@Tropic.Op.subRow q7 _ _)))
   have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q12 _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q18 _ _ q15 q19) _ (@Tropic.Lin.rzPlus q7 q12 _ q21 _ (Tropic.Lin.rzNeg _ _ _ q14))) _ q39
   have q41 := Tropic.spot_intro q7 q12 17 (Tropic.Op.sub q7 (Sub.dim (U ⊓ Hom.ker f) + Sub.dim (Hom.image f U)) (Sub.dim U)) 43 rfl rfl
   have q42 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ _) (@Hom.dim_inf_ker_add_image G κ C V W f U))
   have q43 := Tropic.spot_intro q7 q12 18 (Tropic.Op.sub q7 (Sub.dim (Hom.image f U)) (dim W)) 43 rfl rfl
   have q44 := Tropic.Op.leSub q7 (Sub.dim (Hom.image f U)) (dim W)
   have q45 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Sub.dim (Hom.image f U)) (dim W))) q44 (@Sub.dim_le G κ C W (Hom.image f U))
   have q46 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q41 q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q43 q45)
   have q47 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q40) _ q46
   have q49 := fun (q37 : ¬Tropic.Good q7 true true q10) => Tropic.Lin.finish q7 q12 true q10 true (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.spot_intro q7 q12 13 q10 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 18)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 18))))) q47 0 (@Tropic.checked q7 q12 _ 43 rfl rfl) q37
   have q50 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q12 13 q10 43 rfl rfl) (byContradiction q49)
   have q51 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) q50 2
   have q52 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ _) (@Hom.dim_inf_ker_add_image G κ C V W f U))
   have q53 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q41 q52) 2
   have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q11 _ (Tropic.spot_intro q7 q12 19 q11 43 rfl rfl) q3 _ (Tropic.spot_intro q7 q12 5 q3 43 rfl rfl) q2 _ (Tropic.spot_intro q7 q12 3 q2 43 rfl rfl)
     (@Tropic.Op.subRow q7 q2 q3))) _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 12 _ 43 rfl rfl) _ _ q15 _ _ q18 (@Tropic.Op.subRow q7 _ _))
   have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q12 _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q18 _ _ q15 q19) _ (Tropic.Lin.rzNeg _ _ _ q14)) _ q59
   have q61 := Tropic.spot_intro q7 q12 12 (Tropic.Op.sub q7 (Sub.dim (Hom.image f U)) (Sub.dim U)) 43 rfl rfl
   have q62 := Tropic.Op.leSub q7 (Sub.dim (Hom.image f U)) (Sub.dim U)
   have q63 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Sub.dim (Hom.image f U)) (Sub.dim U))) q62 (@Hom.dim_image_le G κ C V W f U)
   have q64 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q60) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q61 q63)
   have q66 := fun (q58 : ¬Tropic.Good q7 true true q11) => Tropic.Lin.finish q7 q12 true q11 true (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.spot_intro q7 q12 19 q11 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot
     (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) q64 0 (@Tropic.checked q7 q12 _ 43 rfl rfl) q58
   have q67 := @Iff.mpr _ (Tropic.Good q7 true true q11) (Tropic.Op.leSub q7 q2 q3) (byContradiction q66)
   have q74 := @Iff.mpr _ (Tropic.Good q7 true true q10) (Tropic.Op.leSub q7 (Sub.dim (U ⊓ Hom.ker f)) q3) (byContradiction q49)
   have q80 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) (@Tropic.Lin.ofGood q7 q12 _ q9 _ _ _ q61 q63) 2
   have q83 := fun (q1 : ¬(Sub.dim (U ⊓ Hom.ker f) ≤ q3 ∧ q2 ≤ q3 ∧ q5 ≤ q3)) => have q70 := (fun (q57 : Tropic.Good q7 true true q9) => have q68 := (And.intro q67 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q5 q3) q57) :); have q69 := (And.intro
     (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ q3) (byContradiction q49)) q68 :); (q1 q69 :) :); have q72 := (fun (q29 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q9 (Tropic.Op.sub q7 q5 q4)) => have q54 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (@Tropic.spot_intro q7 q12 15 _ 43 rfl rfl) q29 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) q54 _ q53 :); have q56 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q36 _ q51) _ q55 :); (Tropic.Lin.finish q7 q12 true q9 true (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.spot_intro q7 q12 11 q9 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16))))) 2))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 17)) 2))) q56 0 (@Tropic.checked q7 q12 _ 43 rfl rfl) q70 :) :); have q76 := (fun (q73 : Tropic.Good q7 false false q9) =>
     have q75 := (@Iff.mpr _ (Tropic.Good q7 true true q9) (Tropic.Op.leSub q7 q5 q3) (Tropic.Step.of_zero _ _ true q73) :); (q1 (And.intro q74 (And.intro q67 q75)) :) :); have q77 := (Tropic.Step.cmp_link _ _ _ _
     (byContradiction q72) q76 :); have q78 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q5 q8) true (Tropic.Op.maxComp q7 q4 q8 q77) :); have q79 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q7 q12 9 _ 43 rfl rfl) q78 :);
     have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))) q79 _ q80 :);
     (Tropic.Lin.finish q7 q12 true q9 true (Tropic.Pack.spot (Nat.pow 43 11)) (@Tropic.spot_intro _ _ 11 _ 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot
        (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 43 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11))
        (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 2)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) 2)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))) (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 43 12))) 2))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q81) 0 (@Tropic.checked q7 q12 _ 43 rfl rfl) q70 :)
   exact byContradiction q83)

theorem leak_send (A B : V.Sub) : (send f s A).leak (send f s B) ≤ A.leak B := by
  rw [← s.leak_up,send,send,s.up_down,s.up_down]
  apply (Sub.leak_sup_le ..).trans
  rw [Sub.leak_self,add_zero]
  apply (Sub.leak_inf_le ..).trans
  rw [Sub.leak_self,add_zero]
  exact (f.leak_preimage_le ..).trans (f.leak_image_le ..)

theorem leak_image {A B U : V.Sub} (a : A ≤ U) (b : B ≤ U) :
    A.leak B ≤ (f.image A).leak (f.image B) + cost f U := by
  rw [Sub.leak_eq,Sub.leak_eq,← f.image_sup]
  have h : ((A ⊔ B) ⊓ f.ker).dim ≤ cost f U :=
    (Sub.dim_mono (inf_le_inf (sup_le a b) le_rfl)).trans (cost_bounds f U).1
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := A ⊔ B
   let q3 := Sub.dim q2 - Sub.dim B
   let q4 := Sub.dim (Hom.image f q2)
   let q5 := Sub.dim (Hom.image f B)
   let q6 := q4 - q5
   let q7 := q6 + cost f U
   have q8 := @Scale.instIsStrictOrderedRingR G
   let q9 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q8 }
   let q10 := Tropic.Op.sub q9 q3 q7
   let q11 := Sub.dim (q2 ⊓ Hom.ker f)
   let q12 := Tropic.Op.sub q9 q11 (cost f U)
   let q13 := Tropic.Op.sub q9 (q11 + q4) (Sub.dim q2)
   let q14 := Tropic.Op.sub q9 q5 (Sub.dim B)
   let q15 : (Tropic.Basis q9) := { base := 29, env := Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q3) (Tropic.fork q9 1 (fun h => Sub.dim B) fun h => Sub.dim q2)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q6)
                                      fun h => q5) (Tropic.fork q9 5 (fun h => q4) fun h => cost f U))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => q7) (Tropic.fork q9 8 (fun h => q10) fun h => q12)) (Tropic.fork q9 11 (Tropic.fork q9 10
     (fun h => q11) fun h => q11 + q4) (Tropic.fork q9 12 (fun h => q13) fun h => q14))) }
   have q16 := Tropic.spot_intro q9 q15 1 (Sub.dim B) 29 rfl rfl
   have q17 := Tropic.spot_intro q9 q15 2 (Sub.dim q2) 29 rfl rfl
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q15 0 q3 29 rfl rfl) _ _ q16 _ _ q17 (Tropic.Op.subRow q9 (Sub.dim q2) (Sub.dim B))
   have q19 := Tropic.Lin.radd q9 q15 q6 (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro q9 q15 3 q6 29 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.spot_intro q9 q15 4 q5 29 rfl rfl) q4 (Tropic.Pack.spot (Nat.pow 29 5))
     (Tropic.spot_intro q9 q15 5 q4 29 rfl rfl) (Tropic.Op.subRow q9 q4 q5)
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q15 _ (@Tropic.Lin.radd q9 q15 q6 _ (Tropic.spot_intro q9 q15 3 q6 29 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 6 _ 29 rfl rfl) q7 _
     (@Tropic.spot_intro q9 q15 7 q7 29 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q9 q15 _ (@Tropic.Lin.radd q9 q15 q10 _ (@Tropic.spot_intro q9 q15 8 q10 29 rfl rfl) q7 _ (@Tropic.spot_intro q9 q15 7 q7 29 rfl rfl) q3 _
     (Tropic.spot_intro q9 q15 0 q3 29 rfl rfl) (@Tropic.Op.subRow q9 q3 q7)))
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q15 13 q14 29 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q9 q15 4 q5 29 rfl rfl) (Tropic.Op.subRow q9 q5 (Sub.dim B))
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q15 _ (@Tropic.Lin.radd q9 q15 q13 _ (@Tropic.spot_intro q9 q15 12 q13 29 rfl rfl) _ _ q17 _ _ (@Tropic.spot_intro q9 q15 11 _ 29 rfl rfl) (@Tropic.Op.subRow q9 _ _))) _ q22
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q15 _ (@Tropic.Lin.radd q9 q15 q12 _ (@Tropic.spot_intro q9 q15 9 q12 29 rfl rfl) _ _ (@Tropic.spot_intro q9 q15 6 _ 29 rfl rfl) q11 _
     (@Tropic.spot_intro q9 q15 10 q11 29 rfl rfl) (@Tropic.Op.subRow q9 q11 _)) _ (@Tropic.Lin.radd q9 q15 q11 _ (@Tropic.spot_intro q9 q15 10 q11 29 rfl rfl) q4 _ (Tropic.spot_intro q9 q15 5 q4 29 rfl rfl) _ _
     (@Tropic.spot_intro q9 q15 11 _ 29 rfl rfl) rfl)) _ q23
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21) _ q24
   have q26 := @Iff.mp _ (Tropic.Good q9 true true q12) (Tropic.Op.leSub q9 q11 (cost f U)) h
   have q27 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q9 q15 9 q12 29 rfl rfl) q26
   have q28 := Tropic.Lin.plus q9 q15 true q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9))
     (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))))) (Tropic.Lin.ofZero _ _ true q10 _ q25) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 9))) q27
   have q29 := @Iff.mp _ (Tropic.Good q9 false false q13) (@Tropic.Op.eqSub q9 _ _) (@Hom.dim_inf_ker_add_image G κ C V W f q2)
   have q30 := Tropic.Lin.ofGood q9 q15 true q10 false q13 (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.spot_intro q9 q15 12 q13 29 rfl rfl) (Tropic.Step.of_zero _ _ false q29)
   have q31 := @Iff.mp _ (Tropic.Good q9 true true q14) (Tropic.Op.leSub q9 q5 (Sub.dim B)) (@Hom.dim_image_le G κ C V W f B)
   have q32 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q9 q15 13 q14 29 rfl rfl) q31
   have q33 := Tropic.Lin.plus q9 q15 true q10 (Tropic.Pack.spot (Nat.pow 29 12)) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) q32
   have q38 := fun (q1 : ¬q3 ≤ q7) => have q36 := (fun (q34 : Tropic.Good q9 true true q10) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q3 q7) q34) :);
     (Tropic.Lin.finish q9 q15 true q10 true (Tropic.Pack.spot (Nat.pow 29 8)) (@Tropic.spot_intro _ _ 8 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
        (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 6)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 29 0))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot
        (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 29 13))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q33) 0 (@Tropic.checked q9 q15 _ 29 rfl rfl) q36 :)
   exact byContradiction q38)

/-- Read when costs on U and on `L ⊔ s.hi` are both small.
Images f(A), f(B) preserve leakage up to the first cost.
And modulo f(L), the pad nearly covers the target, up to the second:
so this leakage is captured when feeding back. -/
theorem leak_send_lower {A B L U : V.Sub} (a : A ≤ U) (b : B ≤ U)
    (l : L ≤ A) (m : L ≤ B) (low : s.lo ≤ L) :
    A.leak B ≤ (send f s A).leak (send f s B) + (cost f U + cost f (L ⊔ s.hi)) := by
  let M := f.image (L ⊔ s.hi)
  have la : L ≤ f.preimage (f.image A) := Hom.image_le.mp (f.image_mono l)
  have lb : L ≤ f.preimage (f.image B) := Hom.image_le.mp (f.image_mono m)
  have sb : s.up (send f s B) ≤ f.preimage (f.image B) := by
    rw [send,s.up_down]; exact sup_le inf_le_left (low.trans lb)
  have h : (f.image A ⊓ M).leak (f.image B) ≤ (send f s A).leak (send f s B) := by
    unfold M
    rw [inf_comm,← Hom.image_inf_preimage,f.leak_image,sup_inf_assoc_of_le _ la]
    rw [Sub.sup_leak, Sub.leak_eq_zero.mpr (lb.trans le_sup_right), zero_add,← s.leak_up]
    refine le_trans ?_ (Sub.leak_anti_right _ sb)
    apply Sub.leak_mono_left
    rw [send,s.up_down,inf_comm]
    exact le_sup_left
  have q := Sub.leak_anti_right (f.image A)
    (inf_le_right (a := M) (b := f.image B))
  rw [Sub.leak_inf] at q
  have h' : (f.image A).leak M ≤ cost f (L ⊔ s.hi) := by
    apply (Sub.leak_mono_left le_top _).trans
    rw [Sub.top_leak]
    exact (cost_bounds ..).2.1
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := Sub.leak (send f s A) (send f s B)
   let qq3 := cost f (L ⊔ s.hi)
   let qq4 := cost f U + qq3
   let qq5 := qq2 + qq4
   have qq6 := @Scale.instIsStrictOrderedRingR G
   let qq7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq6 }
   let qq8 := Tropic.Op.sub qq7 (Sub.leak A B) qq5
   let qq9 := Hom.image f A
   let qq10 := Tropic.Op.sub qq7 (Sub.leak A B) (Sub.leak qq9 (Hom.image f B) + cost f U)
   let qq11 := Sub.leak (qq9 ⊓ M) (Hom.image f B)
   let qq12 := Tropic.Op.sub qq7 qq11 qq2
   let qq13 := Tropic.Op.sub qq7 (Sub.leak qq9 (Hom.image f B)) (Sub.leak qq9 M + qq11)
   let qq14 := Tropic.Op.sub qq7 (Sub.leak qq9 M) qq3
   let qq15 : (Tropic.Basis qq7) := { base := 33, env := Tropic.fork qq7 7 (Tropic.fork qq7 3 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => cost f U) fun h => qq3) (Tropic.fork qq7 2 (fun h => qq4) fun h => qq2)) (Tropic.fork qq7 5
                                        (Tropic.fork qq7 4 (fun h => qq5) fun h => qq8) (Tropic.fork qq7 6 (fun h => Sub.leak A B) fun h => Sub.leak qq9 (Hom.image f B)))) (Tropic.fork qq7 11 (Tropic.fork qq7 9 (Tropic.fork qq7 8 (fun h =>
     Sub.leak qq9 (Hom.image f B) + cost f U) fun h => qq10) (Tropic.fork qq7 10 (fun h => qq12) fun h => qq11)) (Tropic.fork qq7 13 (Tropic.fork qq7 12 (fun h => Sub.leak qq9 M) fun h => Sub.leak qq9 M + qq11) (Tropic.fork qq7 14 (fun h =>
     qq13) fun h => qq14))) }
   have qq16 := Tropic.spot_intro qq7 qq15 0 (cost f U) 33 rfl rfl
   have qq17 := Tropic.Lin.radd _ _ _ _ qq16 _ _ (Tropic.spot_intro qq7 qq15 1 qq3 33 rfl rfl) _ _ (Tropic.spot_intro qq7 qq15 2 qq4 33 rfl rfl) (@Eq.refl (Scale.R G) qq4)
   have qq18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq15 3 qq2 33 rfl rfl) _ _ (Tropic.spot_intro qq7 qq15 2 qq4 33 rfl rfl) _ _ (Tropic.spot_intro qq7 qq15 4 qq5 33 rfl rfl) rfl
   have qq19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq17) _ (Tropic.Lin.rzNeg _ _ _ qq18)
   have qq20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq15 _ (@Tropic.Lin.radd qq7 qq15 qq8 _ (@Tropic.spot_intro qq7 qq15 5 qq8 33 rfl rfl) qq5 _ (Tropic.spot_intro qq7 qq15 4 qq5 33 rfl rfl) _ _
     (@Tropic.spot_intro qq7 qq15 6 _ 33 rfl rfl) (@Tropic.Op.subRow qq7 _ qq5))) _ (@Tropic.Lin.radd qq7 qq15 _ _ (@Tropic.spot_intro qq7 qq15 7 _ 33 rfl rfl) _ _ qq16 _ _ (@Tropic.spot_intro qq7 qq15 8 _ 33 rfl rfl) rfl)
   have qq21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq15 _ _ (@Tropic.spot_intro qq7 qq15 12 _ 33 rfl rfl) qq11 _ (@Tropic.spot_intro qq7 qq15 11 qq11 33 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq15 13 _ 33 rfl rfl) rfl) _
     (@Tropic.Lin.rzPlus qq7 qq15 _ (@Tropic.Lin.radd qq7 qq15 qq13 _ (@Tropic.spot_intro qq7 qq15 14 qq13 33 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq15 13 _ 33 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq15 7 _ 33 rfl rfl)
     (@Tropic.Op.subRow qq7 _ _)) _ (@Tropic.Lin.radd qq7 qq15 qq14 _ (@Tropic.spot_intro qq7 qq15 15 qq14 33 rfl rfl) qq3 _ (Tropic.spot_intro qq7 qq15 1 qq3 33 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq15 12 _ 33 rfl rfl)
     (@Tropic.Op.subRow qq7 _ qq3)))
   have qq22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq7 qq15 _ (@Tropic.Lin.radd qq7 qq15 qq10 _ (@Tropic.spot_intro qq7 qq15 9 qq10 33 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq15 8 _ 33 rfl rfl) _ _
     (@Tropic.spot_intro qq7 qq15 6 _ 33 rfl rfl) (@Tropic.Op.subRow qq7 _ _)) _ (@Tropic.Lin.radd qq7 qq15 qq12 _ (@Tropic.spot_intro qq7 qq15 10 qq12 33 rfl rfl) qq2 _ (Tropic.spot_intro qq7 qq15 3 qq2 33 rfl rfl) qq11 _
     (@Tropic.spot_intro qq7 qq15 11 qq11 33 rfl rfl) (@Tropic.Op.subRow qq7 qq11 qq2))) _ qq21
   have qq23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq19 _ qq20) _ qq22
   have qq24 := @Iff.mp _ (Tropic.Good qq7 true true qq10) (@Tropic.Op.leSub qq7 _ _) (@leak_image _ _ _ _ W f _ _ _ a b)
   have qq25 := Tropic.Lin.ofGood _ _ _ qq8 _ _ _ (Tropic.spot_intro qq7 qq15 9 qq10 33 rfl rfl) qq24
   have qq26 := Tropic.Lin.plus qq7 qq15 true qq8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9))
     (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot
     (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))))))) (Tropic.Lin.ofZero _ _ true qq8 _ qq23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) qq25
   have qq27 := @Iff.mp _ (Tropic.Good qq7 true true qq12) (Tropic.Op.leSub qq7 qq11 qq2) h
   have qq28 := Tropic.Lin.ofGood _ _ _ qq8 _ _ _ (Tropic.spot_intro qq7 qq15 10 qq12 33 rfl rfl) qq27
   have qq29 := @Iff.mp _ (Tropic.Good qq7 true true qq13) (@Tropic.Op.leSub qq7 _ _) q
   have qq30 := Tropic.Lin.ofGood _ _ _ qq8 _ _ _ (Tropic.spot_intro qq7 qq15 14 qq13 33 rfl rfl) qq29
   have qq31 := @Iff.mp _ (Tropic.Good qq7 true true qq14) (Tropic.Op.leSub qq7 (Sub.leak qq9 M) qq3) h'
   have qq32 := Tropic.Lin.ofGood _ _ _ qq8 _ _ _ (Tropic.spot_intro qq7 qq15 15 qq14 33 rfl rfl) qq31
   have qq33 := Tropic.Lin.plus qq7 qq15 true qq8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) qq30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))) qq32
   have qq34 := Tropic.Lin.plus qq7 qq15 true qq8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) qq28 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15)))) qq33
   have qq39 := fun (qq1 : ¬Sub.leak A B ≤ qq5) => have qq37 := (fun (qq35 : Tropic.Good qq7 true true qq8) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq7 _ qq5) qq35) :);
     (Tropic.Lin.finish qq7 qq15 true qq8 true (Tropic.Pack.spot (Nat.pow 33 5)) (@Tropic.spot_intro _ _ 5 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot
        (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot
        (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))))))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 33 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 33 15)))))) (Tropic.Lin.plus _ _ _ _ _ qq26 _ qq34) 0 (@Tropic.checked qq7 qq15 _ 33 rfl rfl) qq37 :)
   exact byContradiction qq39)

end OAI.NumberTheory.RankCircuits.XTR.Dither
