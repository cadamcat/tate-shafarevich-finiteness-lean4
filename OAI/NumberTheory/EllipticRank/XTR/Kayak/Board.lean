-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Initial

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

def short : ℕˢ := Current.base^3
def rounds : ℕˢ := Current.base^50

theorem short_cast : (short:ℝˢ) = (base:ℝˢ)^3 := by
  unfold short; rw [hnatCast_pow]
theorem rounds_cast : (rounds:ℝˢ) = (base:ℝˢ)^50 := by
  unfold rounds; rw [hnatCast_pow]

abbrev Size := HFin (short+1)
abbrev Time := HFin rounds
abbrev Pair := Size ×ᵢ Size
/-- At each round, two lengths to turn into left and right retirement blocks. -/
abbrev Stream := Draw rounds Pair

instance : root.Small Size := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 : (Hy ℝ) := hnatCast (short + 1)
                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                    let q6 := Slack 700000000
                                                    let q7 := Tropic.Step.zero q5
                                                    have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Slack_growth _))
                                                      (Tropic.Step.of_zero q5 q6 true q3)
                                                    let q10 := Tropic.Step.one q5
                                                    have q11 := Tropic.Step.cmp_link q5 (Scale.v root) q6 q10 (@And.right _ _ (@SlackS_cmp _)) q9
                                                    let q12 : (Hy ℝ) := hnatCast Current.base
                                                    let q13 := Tropic.Step.cost q5 q12
                                                    let q14 := Q 509999999
                                                    let q15 := Tropic.Op.pow q5 q12 2
                                                    let q16 := Tropic.Op.pow q5 q12 1
                                                    let q17 := Tropic.Step.cost q5 (Scale.v root)
                                                    have q18 := Tropic.spot_intro q5 (({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q10) fun h => q12))
                                                                                           (Tropic.fork q5 3 (fun h => q14) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q14) fun h => q6))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                                      q2) (Tropic.fork q5 7 (fun h => q15) fun h => q16)) (Tropic.fork q5 9 (fun h => q12 ^ 3) (Tropic.fork q5 10 (fun h => q17) fun h => Scale.v root))) } : (Tropic.Basis q5)) :) 4
                                                      (Tropic.Step.cost q5 q14) 23 rfl rfl
                                                    let q19 := Tropic.Step.two q5
                                                    let q20 := Tropic.Mag.join q5 q19 q14
                                                    let q21 := Tropic.Mag.join q5 q20 (Scale.v root)
                                                    have q22 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q21)
                                                    have q23 := Tropic.Mag.marked _ _ _ _ _ q18 (Tropic.Mag.rightMark _ _ _ _ q22)
                                                    have q26 := fun (q24 : Tropic.Good q5 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q7 q14) (@And.left _ _ (@Q_large _))
                                                      (Tropic.Step.of_zero q5 q14 true q24)
                                                    have q27 := Tropic.Mag.weak _ _ _ q19 _ _ (@Tropic.spot_intro q5 _ 3 q14 23 rfl rfl) _ _ q18 (Tropic.Step.cost_lb q5 q14) q26 (Tropic.Mag.leftMark _ _ _ _ q22)
                                                    have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q10 23 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q23 _ q27)
                                                    have q29 := Tropic.spot_intro q5 (({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q10) fun h => q12))
                                                                                           (Tropic.fork q5 3 (fun h => q14) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q14) fun h => q6))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                                      q2) (Tropic.fork q5 7 (fun h => q15) fun h => q16)) (Tropic.fork q5 9 (fun h => q12 ^ 3) (Tropic.fork q5 10 (fun h => q17) fun h =>
                                                      Scale.v root))) } : (Tropic.Basis q5)) :) 1 q10 23 rfl rfl
                                                    have q30 := Tropic.spot_intro q5 (({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q10) fun h => q12))
                                                                                           (Tropic.fork q5 3 (fun h => q14) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q14) fun h => q6))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                                      q2) (Tropic.fork q5 7 (fun h => q15) fun h => q16)) (Tropic.fork q5 9 (fun h => q12 ^ 3) (Tropic.fork q5 10 (fun h => q17) fun h =>
                                                      Scale.v root))) } : (Tropic.Basis q5)) :) 3 q14 23 rfl rfl
                                                    have q31 := @Iff.mp _ (¬Tropic.Cmp q5 q19 q14 q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                    have q32 := Tropic.checked q5 (({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q10) fun h => q12)) (Tropic.fork q5 3
                                                                                        (fun h => q14) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q14) fun h => q6))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7
                                                      (fun h => q15) fun h => q16)) (Tropic.fork q5 9 (fun h => q12 ^ 3) (Tropic.fork q5 10 (fun h => q17) fun h => Scale.v root))) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.plus
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))))) 23 rfl rfl
                                                    have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q30 q31 q11 _ q28 q32
                                                    have q34 := @Iff.mp _ (¬Tropic.Cmp q5 q14 q6 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                    have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q5 _ 5 q6 23 rfl rfl) q34 q11 _ (@Tropic.Mag.weak q5 _ q21 _ q6 _
                                                      (@Tropic.spot_intro q5 _ 5 q6 23 rfl rfl) q10 _ q29 (@And.right _ _ (@SlackS_cmp _)) q9 (@Tropic.Mag.rightMark q5 q21 q20 _ (Tropic.Mag.rootMark q5 q21)))
                                                      (@Tropic.checked q5 _ _ 23 rfl rfl)
                                                    have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q20 q14 _ q18 (@Tropic.Mag.rightMark q5 q20 q19 q14 (@Tropic.Mag.rootMark q5 q20))) _
                                                      (@Tropic.Mag.weak q5 _ q20 q19 q14 _ q30 _ _ q18 (Tropic.Step.cost_lb q5 q14) q26 (@Tropic.Mag.leftMark q5 q20 q19 q14 (@Tropic.Mag.rootMark q5 q20)))
                                                    have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q20 _ (@Tropic.Mag.ofOne q5 _ _ q29)) _ q37
                                                    have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q30 q31 q11 _ q38 q32
                                                    have q43 := fun (q41 : Tropic.Good q5 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q41)
                                                    have q44 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q20)
                                                    have q52 := fun (q40 : Tropic.Cmp q5 q19 q17 q10) => have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 10 q17 23 rfl rfl) _ _ q29 q40 q43 q44 :);
                                                      have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.marked q5 _ q20 q14 _ q18 (@Tropic.Mag.rightMark q5 q20 q19 q14 (Tropic.Mag.rootMark q5 q20))) :);
                                                      have q47 := (Tropic.Mag.plus _ _ _ _ q46 _ (@Tropic.Mag.plus q5 _ q20 _ (@Tropic.Mag.weak q5 _ q20 q19 q14 _ q30 _ _ q18 (Tropic.Step.cost_lb q5 q14) q26 q44) _
                                                      (@Tropic.Mag.strong q5 _ q20 q19 q10 _ q29 q14 _ q30 q31 q11)) :); have q48 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 10 q17 23 rfl rfl) _ q47
                                                      (@Tropic.checked q5 _ _ 23 rfl rfl) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 q6 23 rfl rfl) _ _ q29 (@And.right _ _ (@SlackS_cmp _)) q9 q48 :);
                                                      have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q5 _ 5 q6 23 rfl rfl) q34 q11 _ q49 (@Tropic.checked q5 _ _ 23 rfl rfl) :);
                                                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q50) :)
                                                    have q53 := Tropic.spot_intro q5 (({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q10) fun h => q12))
                                                                                           (Tropic.fork q5 3 (fun h => q14) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q14) fun h => q6))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                                      q2) (Tropic.fork q5 7 (fun h => q15) fun h => q16)) (Tropic.fork q5 9 (fun h => q12 ^ 3) (Tropic.fork q5 10 (fun h => q17) fun h =>
                                                      Scale.v root))) } : (Tropic.Basis q5)) :) 10 q17 23 rfl rfl
                                                    have q54 := Tropic.spot_intro q5 (({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q10) fun h => q12))
                                                                                           (Tropic.fork q5 3 (fun h => q14) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q14) fun h => q6))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                                      q2) (Tropic.fork q5 7 (fun h => q15) fun h => q16)) (Tropic.fork q5 9 (fun h => q12 ^ 3) (Tropic.fork q5 10 (fun h => q17) fun h => Scale.v root))) } : (Tropic.Basis q5)) :) 11
                                                      (Scale.v root) 23 rfl rfl
                                                    have q55 := Tropic.Mag.weak _ _ _ q19 _ _ q53 _ _ q54 (Tropic.Step.cost_ub _ _ q52) q43 q44
                                                    have q56 := Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.cost_ub _ _ q52) q43
                                                    have q59 := fun (q57 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q57)
                                                    have q69 := fun (q36 : Tropic.Cmp q5 q19 q13 q10) => have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q13 23 rfl rfl) _ _ q29 q36 q59 q44 :);
                                                      have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q20 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q29))) _ q60 :); have q62 := (Tropic.Mag.forceMark _ _ _ _ _
                                                      (@Tropic.spot_intro q5 _ 0 q13 23 rfl rfl) _ q61 (@Tropic.checked q5 _ _ 23 rfl rfl) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ q54 _ _ q29 (@And.left _ _ root_cmp) q56 q62 :);
                                                      have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q20 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q29))) _ (Tropic.Mag.plus _ _ _ _ q55 _ q63) :);
                                                      have q65 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 10 q17 23 rfl rfl) _ q64 (@Tropic.checked q5 _ _ 23 rfl rfl) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _
                                                      (@Tropic.spot_intro q5 _ 5 q6 23 rfl rfl) _ _ q29 (@And.right _ _ (@SlackS_cmp _)) q9 q65 :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _
                                                      (@Tropic.spot_intro q5 _ 5 q6 23 rfl rfl) q34 q11 _ q66 (@Tropic.checked q5 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q67) :)
                                                    have q70 := Tropic.spot_intro q5 (({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q10) fun h => q12))
                                                                                           (Tropic.fork q5 3 (fun h => q14) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q14) fun h => q6))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                                      q2) (Tropic.fork q5 7 (fun h => q15) fun h => q16)) (Tropic.fork q5 9 (fun h => q12 ^ 3) (Tropic.fork q5 10 (fun h => q17) fun h =>
                                                      Scale.v root))) } : (Tropic.Basis q5)) :) 0 q13 23 rfl rfl
                                                    have q71 := Tropic.spot_intro q5 (({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q10) fun h => q12))
                                                                                           (Tropic.fork q5 3 (fun h => q14) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q14) fun h => q6))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                                      q2) (Tropic.fork q5 7 (fun h => q15) fun h => q16)) (Tropic.fork q5 9 (fun h => q12 ^ 3) (Tropic.fork q5 10 (fun h => q17) fun h =>
                                                      Scale.v root))) } : (Tropic.Basis q5)) :) 2 q12 23 rfl rfl
                                                    have q72 := Tropic.Mag.weak _ _ _ q19 _ _ q70 _ _ q71 (Tropic.Step.cost_ub _ _ q69) q59 (Tropic.Mag.leftMark _ _ _ _ q22)
                                                    have q73 := Tropic.Mag.plus _ _ _ _ q72 _ (@Tropic.Mag.weak q5 _ q21 _ q12 _ q71 q10 _ q29 (@And.right _ _ root_cmp) (@Tropic.Step.cmp_link q5 q19 q13 q12
                                                      (Tropic.Step.cost_ub _ _ q69) q59) (@Tropic.Mag.rightMark q5 q21 q20 _ (Tropic.Mag.rootMark q5 q21)))
                                                    have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q21 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q29))) _ q73
                                                    have q75 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q13 23 rfl rfl) _ q74 (@Tropic.checked q5 _ _ 23 rfl rfl)
                                                    have q76 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q70 q75) 3
                                                    have q77 := Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.times q5 _ q21 _ (@Tropic.Mag.weak q5 _ q21 q19 q12 _ q71 q13 _ q70 (@Tropic.Step.cost_lb q5 q12)
                                                      (@Tropic.Step.cmp_link q5 q19 q13 q12 (Tropic.Step.cost_ub _ _ q69) q59) (Tropic.Mag.leftMark _ _ _ _ q22)) 3)
                                                    have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q21 _ (@Tropic.Mag.ofOne q5 _ _ q29)) _ q77
                                                    have q79 := Tropic.Mag.ofUnit _ _ q21 _ (@Tropic.Mag.ofMul q5 _ q12 _ q71 q12 _ q71 q15 _ (@Tropic.spot_intro q5 _ 7 q15 23 rfl rfl) (@Tropic.Op.powTwo q5 q12)
                                                      (@Tropic.Step.prod_nz q5 q12 q12 q15 (@Tropic.Op.powTwo q5 q12) (@Tropic.Step.cmp_link q5 q19 q13 q12 (Tropic.Step.cost_ub _ _ q69) q59) (@Tropic.Step.cmp_link q5 q19 q13 q12
                                                      (Tropic.Step.cost_ub _ _ q69) q59)))
                                                    have q81 := Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.cost_ub _ _ q69) q59
                                                    have q84 := fun (q82 : ¬Tropic.Good q5 true false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Slack_growth _))
                                                      (Tropic.Step.sign_cover _ _ q82)
                                                    let q85 := Tropic.Op.mul q5 q6 q12
                                                    have q86 := Tropic.Step.prod_sign q5 q6 q12 q85 (@Eq.refl (Hy ℝ) q85) false false (Classical.byContradiction q84) (Cash.NSARules.nat_nonneg (SlackN 700000000))
                                                    have q87 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q5 q12)
                                                    let q88 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                    have q89 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q88
                                                    have q90 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
                                                    have q91 := Tropic.X.NF.scale q5 q12 q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q88) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q88) 0 1 0 0 rfl q87
                                                      (Tropic.X.NF.atom q5 q12) q90
                                                    have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q88 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q98 := fun (q80 : Tropic.Good q5 false false q16) => have q92 := (Tropic.X.D.good _ _ q12 _ _ _ q91 (Tropic.Step.of_zero _ _ true q80) :); have q95 := (Tropic.X.D.doneNeg _ _ _ _ _
                                                      (Tropic.X.D.negate _ _ _ _ _ q92 q93) (Tropic.X.NF.atom q5 q12) q94 :); have q96 := (Tropic.Step.prod_sign _ _ _ q85 rfl _ _ (Classical.byContradiction q84) q95 :);
                                                      (Tropic.Step.prod_nz q5 q6 q12 q85 (@Eq.refl (Hy ℝ) q85) q9 q81 (Tropic.Step.sign_zero _ _ q86 q96) :)
                                                    have q99 := Tropic.Step.prod_nz q5 q12 q12 q15 (Tropic.Op.powTwo q5 q12) q81 q81
                                                    have q100 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q5 q12 1 2) q98 q99
                                                    have q101 := Tropic.spot_intro q5 (({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q10) fun h => q12))
                                                                                            (Tropic.fork q5 3 (fun h => q14) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q14) fun h => q6))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                                      q2) (Tropic.fork q5 7 (fun h => q15) fun h => q16)) (Tropic.fork q5 9 (fun h => q12 ^ 3) (Tropic.fork q5 10 (fun h => q17) fun h =>
                                                      Scale.v root))) } : (Tropic.Basis q5)) :) 8 q16 23 rfl rfl
                                                    have q102 := Tropic.spot_intro q5 (({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q10) fun h => q12))
                                                                                            (Tropic.fork q5 3 (fun h => q14) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q14) fun h => q6))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                                      q2) (Tropic.fork q5 7 (fun h => q15) fun h => q16)) (Tropic.fork q5 9 (fun h => q12 ^ 3) (Tropic.fork q5 10 (fun h => q17) fun h =>
                                                      Scale.v root))) } : (Tropic.Basis q5)) :) 7 q15 23 rfl rfl
                                                    have q103 := Tropic.spot_intro q5 (({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q10) fun h => q12))
                                                                                            (Tropic.fork q5 3 (fun h => q14) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q14) fun h => q6))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h =>
                                                      q2) (Tropic.fork q5 7 (fun h => q15) fun h => q16)) (Tropic.fork q5 9 (fun h => q12 ^ 3) (Tropic.fork q5 10 (fun h => q17) fun h => Scale.v root))) } : (Tropic.Basis q5)) :) 9
                                                      (q12 ^ 3 :) 23 rfl rfl
                                                    have q104 := Tropic.Mag.ofMul _ _ _ _ q101 _ _ q102 _ _ q103 (Tropic.Op.powSplit q5 q12 1 2) q100
                                                    have q105 := Tropic.Mag.plus _ _ _ _ q79 _ (Tropic.Mag.ofUnit _ _ q21 _ q104)
                                                    have q113 := fun (q106 : ¬Tropic.Cmp q5 q19 q16 q12) => have q107 := (Tropic.X.D.small q5 false q16 false q12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q88)
                                                      (Tropic.X.NF.atom q5 q12) q106 :); have q108 := (Tropic.Step.of_zero _ _ true (Tropic.X.D.donePos _ _ _ _ q107 q91) :); have q109 := (Tropic.X.D.negate _ _ _ _ _
                                                      (Tropic.X.D.good _ _ q12 _ _ _ q91 q108) q93 :); have q110 := (Tropic.X.D.doneNeg _ _ _ _ _ q109 (Tropic.X.NF.atom q5 q12) q94 :); have q111 := (Tropic.Step.prod_sign _ _ _ q85 rfl _ _
                                                      (Classical.byContradiction q84) q110 :); (Tropic.Step.prod_nz q5 q6 q12 q85 (@Eq.refl (Hy ℝ) q85) q9 q81 (Tropic.Step.sign_zero _ _ q86 q111) :)
                                                    have q114 := Tropic.Mag.weak _ _ _ _ _ _ q101 _ _ q71 (Classical.byContradiction q113) q98 (Tropic.Mag.leftMark _ _ _ _ q22)
                                                    have q120 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q121 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                    have q122 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q12 _ _ _ 1 1 q121
                                                    have q123 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
                                                    have q124 := Tropic.X.NF.mul _ q12 q12 q15 _ _ _ (Tropic.Op.powTwo q5 q12) (Tropic.X.NF.atom q5 q12) (Tropic.X.NF.atom q5 q12) q123
                                                    have q125 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q12 _ _ _ 1 2 q121
                                                    have q126 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
                                                    have q127 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q5 q12 1 2) q91 q124 q126
                                                    have q128 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                                      (⟨0, 1, 0⟩) rfl
                                                    have q130 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                                      (⟨1, 0, 0⟩) rfl
                                                    have q131 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast short)
                                                      (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                    have q132 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q130 q131
                                                    have q133 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (hnatCast short) (q12 ^ 3 :)) (Tropic.X.NF.atom q5 (hnatCast short)) q127 q132
                                                    have q134 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _) short_cast)
                                                    have q135 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast short) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                      (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q136 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                                    have q137 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q135 q130 q136
                                                    have q138 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q133 q134) q137
                                                    have q139 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast short)
                                                      (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                    have q140 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q130 q139
                                                    have q141 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf
                                                      (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast short) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                    let q143 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf
                                                      (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast short) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                    have q144 := Tropic.Op.aliasEq q5 q2 (hnatCast short + hnatCast 1) (Cash.NSARules.nat_add short 1)
                                                    have q145 := Tropic.Op.aliasEq q5 (hnatCast 1) q10 Cash.NSARules.nat_one
                                                    have q146 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q121 rfl
                                                    have q147 := Tropic.X.NF.scale q5 q10 (hnatCast 1) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ)
                                                      (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 1 0 0 rfl q145 (Tropic.X.NF.one q5) q146
                                                    have q148 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast short)
                                                      (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                    have q149 := Tropic.X.NF.add q5 (hnatCast short) (hnatCast 1) (hnatCast short + hnatCast 1) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                      (Tropic.X.NF.setup q5) (hnatCast short) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
                                                      (Tropic.X.NF.setup q5))) q143 (@Eq.refl (Hy ℝ) (hnatCast short + hnatCast 1)) (Tropic.X.NF.atom q5 (hnatCast short)) q147 q148
                                                    have q150 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast short) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                    have q151 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q150 rfl
                                                    have q152 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf
                                                      (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast short) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                    have q153 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q146 q151 q152
                                                    have q154 := Tropic.X.NF.scale q5 (hnatCast short + hnatCast 1) q2 q143 q143 0 1 0 0 (@Eq.refl Bool true) q144 q149 q153
                                                    have q155 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q156 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast short) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                      (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q157 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q155 q156 q136
                                                    have q165 := fun (q1 : ¬Scale.Mod root q2) => have q118 := (fun (q116 : Tropic.Cmp q5 q19 q2 q10) => have q117 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q35)
                                                      (@Tropic.Mag.forceOut q5 _ q21 _ q10 _ q29 q2 _ (@Tropic.spot_intro q5 _ 6 q2 23 rfl rfl) q1 q11 _ (@Tropic.Mag.weak q5 _ q21 q19 q2 _
                                                      (@Tropic.spot_intro q5 _ 6 q2 23 rfl rfl) q10 _ q29 q116 (@Tropic.Step.cmp_z q5 _ q2 q10 q1) (Tropic.Mag.leftMark _ _ _ _ q22)) (@Tropic.checked q5 _ _ 23 rfl rfl)) :);
                                                      (Tropic.Mag.finish _ _ q117 :) :); have q119 := (Tropic.X.D.small _ true _ true q10 _ (Tropic.X.NF.one q5) q118 :); have q160 := (fun (q115 : (¬Tropic.Cmp q5 q19 q2 (q12 ^ 3) :)) =>
                                                      have q129 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q127 q115) q128 :); have q142 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q119 q120)
                                                      (Tropic.X.D.plus _ _ _ _ _ _ q129 q138 q140) q141 :); have q158 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (short + 1)) (Tropic.X.D.doneNeg _ _ _ _ _ q142 q154 q157) :);
                                                      (Tropic.Step.cmp_z q5 (Scale.v root) q2 q10 q1 q158 :) :); have q161 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 6 q2 23 rfl rfl) _ _ q103 (Classical.byContradiction q160)
                                                      (Tropic.Step.cmp_z q5 (Scale.v root) q2 q10 q1) (Tropic.Mag.leftMark _ _ _ _ q22) :); have q162 := (Tropic.Mag.plus _ _ _ _ q105 _ (Tropic.Mag.plus _ _ _ _ q114 _ q161) :);
                                                      have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q5 _ 6 q2 23 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q78 _ q162) (@Tropic.checked q5 _ _ 23 rfl
                                                      (@Eq.refl Bool true)) :); have q164 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q35) q163 :); (Tropic.Mag.finish _ _ q164 :)
                                                    exact Classical.byContradiction q165))
instance : root.Small Time := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 : (Hy ℝ) := hnatCast rounds
                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                    let q6 := Slack 700000000
                                                    have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))
                                                      (Tropic.Step.of_zero q5 q6 true q3)
                                                    let q9 := Scale.v root
                                                    let q10 := Tropic.Step.one q5
                                                    have q11 := Tropic.Step.cmp_link q5 q9 q6 q10 (@And.right _ _ (@SlackS_cmp _)) q8
                                                    let q12 : (Tropic.Basis q5) := { base := 205, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast Current.base)) (Tropic.fork q5 4
                                                      (Tropic.fork q5 3 (fun h => hnatCast Current.base ^ 50) fun h => Tropic.Op.sub q5 (hnatCast Current.base) q6) (Tropic.fork q5 5 (fun h => q6) fun h => Tropic.Op.sub q5 q2
                                                      (hnatCast Current.base ^ 50))) }
                                                    have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 0 q10 205 rfl rfl)
                                                    have q14 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q13)
                                                    have q15 := Tropic.spot_intro q5 q12 2 (hnatCast Current.base) 205 rfl rfl
                                                    let q17 := Tropic.Step.two q5
                                                    have q18 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 4 _ 205 rfl rfl) q6 _
                                                      (Tropic.spot_intro q5 q12 5 q6 205 rfl rfl) _ _ q15 (@Tropic.Op.subRow q5 _ q6)))
                                                    have q19 := Tropic.spot_intro q5 q12 4 (Tropic.Op.sub q5 (hnatCast Current.base) q6) 205 rfl rfl
                                                    have q20 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q6) base_cast)
                                                    have q23 := fun (q16 : ¬Tropic.Cmp q5 q17 q6 (hnatCast Current.base)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 2)))
                                                      (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q16) (Tropic.Pack.spot (Nat.pow 205 4)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q19 q20) :);
                                                      (Tropic.Lin.finish q5 q12 true q6 true (Tropic.Pack.spot (Nat.pow 205 5)) (Tropic.spot_intro q5 q12 5 q6 205 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 4)) (Tropic.Pack.spot (Nat.pow 205 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 205 2))) (Tropic.Pack.spot (Nat.pow 205 4)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) 0 (@Tropic.checked q5 q12 _ 205 rfl rfl) (@Iff.mp _ _
                                                      (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))) :)
                                                    have q24 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q8
                                                    have q25 := Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q12 0 q10 205 rfl rfl) (@And.right _ _ root_cmp) q24 (Tropic.Mag.rootMark q5 q9)
                                                    have q26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q14 49) _ (Tropic.Mag.times _ _ _ _ q25 50)
                                                    have q27 := Tropic.spot_intro q5 q12 3 ((hnatCast Current.base ^ 50 : (Hy ℝ)) :) 205 rfl rfl
                                                    have q29 := Tropic.spot_intro q5 q12 6 (Tropic.Op.sub q5 q2 (hnatCast Current.base ^ 50) :) 205 rfl rfl
                                                    have q30 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) rounds_cast)
                                                    have q40 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 0))) 49) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 0)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 205 2)))) 50)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 205 2)) 50) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 205 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 1))))))) 205 rfl rfl
                                                    have q42 := fun (q1 : ¬Scale.Mod root q2) => have q35 := (fun (q33 : Tropic.Good q5 true true q2) => have q34 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast rounds) q33 :);
                                                      (Tropic.Step.cmp_z q5 q9 q2 q10 q1 q34 :) :); have q37 := (fun (q28 : (¬Tropic.Cmp q5 q17 q2 (hnatCast Current.base ^ 50) :)) => have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 205 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q27 q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 6))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q29 q30) :);
                                                      have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ q2 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 6 _ 205 rfl rfl) _ _ q27 q2 _
                                                      (Tropic.spot_intro q5 q12 1 q2 205 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q31 :); (Tropic.Lin.finish q5 q12 true q2 true (Tropic.Pack.spot (Nat.pow 205 1))
                                                      (Tropic.spot_intro q5 q12 1 q2 205 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 205 6)) (Tropic.Pack.spot (Nat.pow 205 3))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 205 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 205 6))))) q32 0
                                                      (@Tropic.checked q5 q12 _ 205 rfl rfl) q35 :) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 205 rfl rfl) _ _ q27 (Classical.byContradiction q37)
                                                      (Tropic.Step.cmp_z q5 q9 q2 q10 q1) (Tropic.Mag.twoMark q5 q9) :); have q39 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q12 q9 _ (@Tropic.Mag.ofPow q5 q12 _ _ q15 _ _
                                                      (@Tropic.spot_intro q5 q12 3 _ 205 rfl rfl) 50 rfl q24)) _ q38 :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q10 205 rfl rfl) _ _
                                                      (Tropic.spot_intro q5 q12 1 q2 205 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q26 _ q39) q40 :); (Tropic.Mag.finish _ _ q41 :)
                                                    exact Classical.byContradiction q42))
instance : Nonempty Size := by unfold Size; (suffices q0 : ∀ (capture : ℕ), @Nonempty (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q11 := fun (q1 : ShelfModel.Stage) => have q9 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 short q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (@instAddHy._proof_1 ℕ instAddNat short 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)
                                                  (@Transfer.tr_std q1 ℕ _)) :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (short + 1) _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q4 :);
                                                  have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q5 :); have q8 := (Transfer.finish _ _ (Transfer.tr_nonempty (HFin (short + 1)) _ q6) (fun (q7 : ShelfModel.Sample) => q0
                                                  (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                                                exact Transfer.doneClose _ _ q11); intro capture); exact ⟨⟨0,by simp⟩⟩
instance : Nonempty Time := by
  have l : 0 < rounds := by (set_option backward.isDefEq.respectTransparency false in
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := Slack 700000000
                             let q6 : (Hy ℝ) := hnatCast Current.base
                             have q7 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q8 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                             have q9 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q7 (@Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q8)
                             have q10 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q6 q5) (Tropic.X.NF.atom q4 q6) (Tropic.X.NF.atom q4 q5) q9
                             have q11 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q6 q5) base_cast)
                             have q13 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q14 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q15 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                               (Tropic.X.NF.setup q4))))
                             have q16 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q14 q15
                             have q20 := fun (q2 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q5 q6) => have q12 := (Tropic.X.D.small q4 true q5 true q6 q8 (Tropic.X.NF.atom q4 q6) q2 :); have q17 := (Tropic.X.D.plus _ _ _ _ _ _
                               (Tropic.X.D.negate _ _ _ _ _ q12 q13) (Tropic.X.D.good _ _ q5 _ _ _ q10 q11) q16 :); have q18 := (Tropic.X.D.doneNeg _ _ _ _ _ q17 (Tropic.X.NF.atom q4 q5) q7 :);
                               (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Slack_growth _)) q18 :)
                             have q23 := fun (q21 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Slack_growth _))
                               (Tropic.Step.of_zero q4 q5 true q21)
                             let q24 := q6 ^ 50
                             let q25 : (Hy ℝ) := hnatCast rounds
                             have q29 := Tropic.Op.aliasEq q4 (hnatCast 0) (Tropic.Step.zero q4) Cash.NSARules.nat_zero
                             have q30 := @Cash.Proof.mzr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                             have q31 := Tropic.X.NF.scale q4 (Tropic.Step.zero q4) (hnatCast 0) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) 0 1 0 0 rfl q29 rfl q30
                             let q32 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                             have q33 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q32)
                             have q34 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q25 (hnatCast 0)) (Tropic.X.NF.atom q4 q25) q31 q33
                             have q36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q40 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                             have q41 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q6 _ _ _ 1 1 q40
                             have q42 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                             have q43 := Tropic.X.NF.powDouble _ q8 1 _ _ (Tropic.X.NF.powFirst q4 q8) q42
                             have q44 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q6 _ _ _ 2 1 q40
                             have q45 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                             have q46 := Tropic.X.NF.powStep q4 q8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                               (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) q43 q45
                             have q47 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q6 _ _ _ 3 3 q40
                             have q48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                             have q49 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q6 _ _ _ 6 6 q40
                             have q50 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                             have q51 := Tropic.X.NF.powDouble _ q8 6 _ _ (Tropic.X.NF.powDouble _ q8 3 _ _ q46 q48) q50
                             have q52 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q6 _ _ _ 12 12 q40
                             have q53 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
                             have q54 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q6 _ _ _ 24 1 q40
                             have q55 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                             let q56 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 24) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                             let q57 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 25) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                             have q58 := Tropic.X.NF.powStep q4 q8 24 q56 q57 (Tropic.X.NF.powDouble _ q8 12 _ _ q51 q53) q55
                             have q59 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q6 _ _ _ 25 25 q40
                             have q60 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                             let q61 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                             have q62 := Tropic.X.NF.powEnd q4 q6 q24 50 q8 q61 rfl (Tropic.X.NF.atom q4 q6) (Tropic.X.NF.powDouble _ q8 25 _ _ q58 q60)
                             have q63 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q64 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q32)
                             have q65 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q63 q64
                             have q66 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q25 q24) (Tropic.X.NF.atom q4 q25) q62 q65
                             have q67 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q25 q24) rounds_cast)
                             have q68 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ)
                               (Tropic.X.NF.setup q4))))
                             have q69 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q37 q68
                             have q74 := fun (q1 : ¬0 < rounds) => have q28 := (fun (q26 : ¬Tropic.Good q4 true true (Tropic.Op.sub q4 q25 (hnatCast 0))) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.strict q4 _ _ _ _) q26) :);
                               have q35 := (Tropic.X.D.good _ _ q25 _ _ _ q34 (Classical.byContradiction q28) :); have q38 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q35 q36) (Tropic.X.NF.atom q4 q25) q37 :);
                               have q39 := (Tropic.X.D.good q4 true q24 true q25 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q32) (Tropic.X.NF.atom q4 q25) q38 :); have q70 := (Tropic.X.D.plus _ _ _ _ _ _
                               (Tropic.X.D.negate _ _ _ _ _ q39 q36) (Tropic.X.D.good _ _ q24 _ _ _ q66 q67) q69 :); have q71 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q4 q6 q24 25 rfl)
                               (Tropic.X.D.doneNeg _ _ _ _ _ q70 q62 q63) :); have q72 := (@Iff.mp (Tropic.Good q4 false false q24) (Tropic.Good q4 false false q6) (Tropic.Step.pow_zero_link q4 q6 q24 49 rfl) q71 :);
                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23 q72 :)
                             exact Classical.byContradiction q74)
  unfold Time; (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → Nonempty (Fin capture) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q15 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q13 := (fun
                     (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 rounds q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
                     have q12 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.tr_nonempty (HFin rounds) _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                     (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q7))) :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 _ (q8 q10)) :);
                     (Transfer.doneBase q7.stage _ q11 :) :); (Transfer.dischargeProof _ _ _ l _ q6 q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
                   exact Transfer.doneClose _ _ q15); clear l; intro capture l); exact ⟨⟨0,l⟩⟩

theorem time_card : (hcard Time:ℝˢ) = rounds := by
  unfold Time; rw [hcard_hFin]
theorem pair_card : (hcard Pair:ℝˢ) = ((short:ℝˢ)+1)^2 := by
  unfold Pair Size; (suffices q0 : ∀ (capture : ℕ), @Eq ℝ (@Nat.cast ℝ _ (@Nat.card (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ
                       (nat_lit 1) One.toOfNat1)))))) ((Nat.cast capture + 1) ^ 2) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let q4 := HFin (short + 1)
                        let q5 := ProdObj q4 q4
                        let q6 := hcard q5
                        have q17 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (hnatCast short + 1)
                        have q18 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast short) 1
                        have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 short q2) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short 1) _
                          (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℕ _)) :); have q8 := (Transfer.Prog.models_push _
                          (fun ρ => ℕ) (fixed ℕ) _ (short + 1) _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _
                          (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Fin (q2 i + 1)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i =>
                          Fin (q2 i + 1)) q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => Fin
                          (q2 i + 1) × Fin (q2 i + 1)) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q5) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                          (fixed ℕ) _ q6 _ (fun i => Nat.card (Fin (q2 i + 1) × Fin (q2 i + 1))) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q15 :);
                          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                          (@hnatCast._proof_1 ℝ Real.instNatCast short) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast short) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q20 :);
                          have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q21 (@Transfer.tr_std q1 ℝ 1) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast short + 1) _
                          (fun i => Nat.cast (q2 i) + 1) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q22) :); have q24 := (Transfer.tr_eq _ _ (hnatCast q6) _ _ _ q16
                          (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q23) :); have q26 := (Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q0 (q2 q25)) :); (Transfer.doneBase q1 _ q26 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
                        exact Transfer.doneClose _ _ q29); intro capture); simp [sq]

def span (a b : ℕˢ) : Mask :=
  Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finset (Fin (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => {i | (delta% (delta% ρ.1).2) ≤ i.val ∧ i.val < (delta% ρ.2)}) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty cols) a) b) Mask (by
      (set_option backward.isDefEq.respectTransparency false in
       have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a q2) => have q14 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 b q4) => have q12 := (fun (q6 : ShelfModel.Sample → ℕ)
         (q7 : Rep q1 cols q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q2 q8 q3 :);
         have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q4 q9 q5 :); have q11 := (Transfer.Prog.fits _ (fun ρ => Finset (Fin ρ.1.1.2)) (fun ρ => {i | ρ.1.2 ≤ i.val ∧ i.val < ρ.2}) _ Mask _ q10
         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q8))) :); (Transfer.doneBase q1 _ q11 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
       exact Transfer.doneClose _ _ q18))

@[simp] theorem mem_span {a b} {i} : i ∈ span a b ↔ a ≤ hval i ∧ hval i < b := by
  (suffices q0 : ∀ (capture : ℕ) {a b : ℕ} {i : Fin capture}, Membership.mem (γ := Finset (Fin capture)) {i : Fin capture | a ≤ i.val ∧ i.val < b} i ↔ a ≤ i.val ∧ i.val < b from (by
      set_option backward.isDefEq.respectTransparency false in
      have q29 := fun (q12 : ShelfModel.Stage) => have q27 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q12 a q13) => have q25 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q12 b q15) => have q23 := (fun (q17 : ShelfModel.Sample → ℕ)
        (q18 : Rep q12 cols q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q17 (@Transfer.Prog.models_empty q12) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q13 q19 q14 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q15 q20 q16 :); have q22 := (Transfer.Prog.fits _ (fun ρ => Finset (Fin ρ.1.1.2)) (fun ρ => {i | ρ.1.2 ≤ i.val ∧ i.val < ρ.2}) _ Mask _ q21
        (@Transfer.Prog.rep_readType q12 _ _ _ _ (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12) (@Transfer.Prog.rep_readType q12 _ _ _ _ q19))) :); (Transfer.doneBase q12 _ q22 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q27 :)
      have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q54 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 a q4) => have q52 := (fun (q6 : ShelfModel.Sample → ℕ)
        (q7 : Rep q1 b q6) => have q50 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q2 (q8.run i))) (q10 : Rep q8.stage i q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _
        (fun i => Fin (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage)
        (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ (fun i => q4 (q8.run i)) q30 (Rep.reidx q5 q8) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ (fun i => q6 (q8.run i)) q31
        (Rep.reidx q7 q8) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ q32 :); have q34 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) (span a b) (fun i => ⟨PUnit.unit, Fin (q2 (q8.run i))⟩) (fun i =>
        {i_1 | q4 (q8.run i) ≤ i_1.val ∧ i_1.val < q6 (q8.run i)}) q11 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ i _ q9 q34 q10 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q35 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ (fun i => q4 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q5 q8) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
        (HFin cols) _ i _ q9 q30 q10 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 cols i) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q9 i).val) q37 q39 :);
        have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q9 i).val) (@Transfer.Prog.models_empty q8.stage) q39 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ (fun i => q6 (q8.run i)) q42 (Rep.reidx q7 q8) :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q43 :);
        have q45 := (Transfer.tr_iff _ _ _ _ q36 (Transfer.tr_and _ _ _ _ q41 q44) :); have q48 := (fun (q46 : ShelfModel.Sample) => @q0 (q2 (q8.run q46)) (q4 (q8.run q46)) (q6 (q8.run q46)) (q9 q46) :); (Transfer.doneBase q8.stage _
        (Transfer.finish _ _ q45 q48) :) :); (Transfer.discharge _ _ Col _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q50 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q56 :)
      exact Transfer.doneClose _ _ q58); clear a b i; intro capture a b i); simp

theorem span_card {a b} (m : b ≤ cols) :
    HFinset.card (span a b) = b - a := by
  (suffices q0 : ∀ {b : ℕ} (capture : ℕ), b ≤ capture → ∀ {a : ℕ}, Finset.card {i : Fin capture | a ≤ i.val ∧ i.val < b} = b - a from (by
      set_option backward.isDefEq.respectTransparency false in
      have q31 := fun (q14 : ShelfModel.Stage) => have q29 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q14 a q15) => have q27 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q14 b q17) => have q25 := (fun (q19 : ShelfModel.Sample → ℕ)
        (q20 : Rep q14 cols q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q19 (@Transfer.Prog.models_empty q14) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q15 q21 q16 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q17 q22 q18 :); have q24 := (Transfer.Prog.fits _ (fun ρ => Finset (Fin ρ.1.1.2)) (fun ρ => {i | ρ.1.2 ≤ i.val ∧ i.val < ρ.2}) _ Mask _ q23
        (@Transfer.Prog.rep_readType q14 _ _ _ _ (@Transfer.Prog.models_push q14 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q14) (@Transfer.Prog.rep_readType q14 _ _ _ _ q21))) :); (Transfer.doneBase q14 _ q24 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℕ) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℕ) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℕ) q29 :)
      have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 b q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q48 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 cols q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :);
        have q47 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q4 (q9.run i)))
        (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ _ q4 q5 q9))) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _
        (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q45 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q9.stage a q11) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ a _ q11 q32 q12 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ (fun i => q2 (q9.run i)) q33 (Rep.reidx q3 q9) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q31) _ q34 :); have q36 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Col) (span a b) (fun i => ⟨PUnit.unit, Fin (q4 (q9.run i))⟩) (fun i => {i_1 | q11 i ≤ i_1.val ∧ i_1.val < q2 (q9.run i)}) q13 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.card._proof_1 Col (span a b)) _ q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q11 q38 q12 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat b a) _ q39 :);
        have q41 := (Transfer.tr_eq _ _ (HFinset.card (span a b)) _ _ _ q37 q40 :); have q43 := (fun (q42 : ShelfModel.Sample) => @q0 _ _ (q10 q42) (q11 q42) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q41 q43) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q45 :) :); (Transfer.dischargeProof _ _ _ m _ q8 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q48 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q50 :)
      exact Transfer.doneClose _ _ q52); clear a b m; intro b capture m a)
  rw [← Nat.card_Ico]
  exact Finset.card_bij (fun i _ => i.val) (by simp) (fun _ _ _ _ => Fin.ext)
    (fun i h => ⟨⟨i,(Finset.mem_Ico.mp h).2.trans_le m⟩, by simpa using h,rfl⟩)

/-- Short display. -/
def deck := span 0 short
theorem deck_card : HFinset.card deck = short := by
  unfold deck; rw [span_card (by (set_option backward.isDefEq.respectTransparency false in
                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                  let q5 := Tropic.Step.one q4
                                  have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                  let q8 := Q 509999999
                                  let q10 := Tropic.Step.zero q4
                                  have q12 := fun (q9 : Tropic.Good q4 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 q10 q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q8 true q9)
                                  let q13 := Tropic.Step.two q4
                                  let q14 := Slack 700000000
                                  let q15 : (Hy ℝ) := hnatCast Current.base
                                  let q16 := Tropic.Op.pow q4 q15 2
                                  let q17 := Tropic.Op.pow q4 q15 1
                                  let q18 := q15 ^ 100
                                  have q19 := Tropic.spot_intro q4 (({ base := 597, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8) fun h => q14))
                                                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q15) fun h => q16) (Tropic.fork q4 6 (fun h => q17) (Tropic.fork q4 7 (fun h => q15 ^ 3) fun h =>
                                    q18))) } : (Tropic.Basis q4)) :) 1 q8 597 rfl rfl
                                  have q20 := Tropic.spot_intro q4 (({ base := 597, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8) fun h => q14))
                                                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q15) fun h => q16) (Tropic.fork q4 6 (fun h => q17) (Tropic.fork q4 7 (fun h => q15 ^ 3) fun h =>
                                    q18))) } : (Tropic.Basis q4)) :) 2 (Tropic.Step.cost q4 q8) 597 rfl rfl
                                  let q21 := Tropic.Mag.join q4 q13 q8
                                  have q22 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q21)
                                  have q23 := Tropic.Mag.weak _ _ _ q13 _ _ q19 _ _ q20 (Tropic.Step.cost_lb q4 q8) q12 q22
                                  have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 597 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q23
                                  have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q5 597 rfl rfl))) _ q24
                                  have q26 := Tropic.spot_intro q4 (({ base := 597, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8) fun h => q14))
                                                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q15) fun h => q16) (Tropic.fork q4 6 (fun h => q17) (Tropic.fork q4 7 (fun h => q15 ^ 3) fun h =>
                                    q18))) } : (Tropic.Basis q4)) :) 0 q5 597 rfl rfl
                                  have q27 := @Iff.mp _ (¬Tropic.Cmp q4 q13 q8 q5) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                  have q28 := Tropic.checked q4 (({ base := 597, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8) fun h => q14))
                                                                      (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q15) fun h => q16) (Tropic.fork q4 6 (fun h => q17) (Tropic.fork q4 7 (fun h => q15 ^ 3) fun h =>
                                    q18))) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 597 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 597 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 597 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 597 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 597 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 597 1))))))) 597 rfl rfl
                                  have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q19 q27 q7 _ q25 q28
                                  have q30 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q14 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                  have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  let q33 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                  let q34 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q33
                                  have q35 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q34
                                  have q36 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q32 q35
                                  have q37 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q15 q14) (Tropic.X.NF.atom q4 q15) (Tropic.X.NF.atom q4 q14) q36
                                  have q38 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q15 q14) base_cast)
                                  have q40 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q42 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                    (Tropic.X.NF.setup q4))))
                                  have q43 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q41 q42
                                  have q47 := fun (q31 : ¬Tropic.Cmp q4 q13 q14 q15) => have q39 := (Tropic.X.D.small q4 true q14 true q15 q34 (Tropic.X.NF.atom q4 q15) q31 :); have q44 := (Tropic.X.D.plus _ _ _ _ _ _
                                    (Tropic.X.D.negate _ _ _ _ _ q39 q40) (Tropic.X.D.good _ _ q14 _ _ _ q37 q38) q43 :); have q45 := (Tropic.X.D.doneNeg _ _ _ _ _ q44 (Tropic.X.NF.atom q4 q14) q32 :);
                                    (@Iff.mp (0 < q14) (¬Tropic.Good q4 true true q14) (Tropic.Op.ltNot q4 q10 q14) (@And.left _ _ (@Slack_growth _)) q45 :)
                                  have q50 := fun (q48 : Tropic.Good q4 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q4 true true q14) (Tropic.Op.ltNot q4 q10 q14) (@And.left _ _ (@Slack_growth _))
                                    (Tropic.Step.of_zero q4 q14 true q48)
                                  have q51 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q50
                                  have q52 := Tropic.Step.prod_nz q4 q15 q15 q16 (Tropic.Op.powTwo q4 q15) q51 q51
                                  have q53 := Tropic.spot_intro q4 (({ base := 597, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8) fun h => q14))
                                                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q15) fun h => q16) (Tropic.fork q4 6 (fun h => q17) (Tropic.fork q4 7 (fun h => q15 ^ 3) fun h =>
                                    q18))) } : (Tropic.Basis q4)) :) 4 q15 597 rfl rfl
                                  have q54 := Tropic.spot_intro q4 (({ base := 597, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8) fun h => q14))
                                                                         (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q15) fun h => q16) (Tropic.fork q4 6 (fun h => q17) (Tropic.fork q4 7 (fun h => q15 ^ 3) fun h =>
                                    q18))) } : (Tropic.Basis q4)) :) 5 q16 597 rfl rfl
                                  have q55 := Tropic.Mag.ofMul _ _ _ _ q53 _ _ q53 _ _ q54 (Tropic.Op.powTwo q4 q15) q52
                                  have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ q21 _ (@Tropic.Mag.ofUnit q4 _ q21 _ (@Tropic.Mag.ofOne q4 _ _ q26)) 97) _ (Tropic.Mag.ofUnit _ _ q21 _ q55)
                                  have q60 := fun (q58 : ¬Tropic.Good q4 true false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q4 true true q14) (Tropic.Op.ltNot q4 q10 q14) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.sign_cover _ _ q58)
                                  let q61 := Tropic.Op.mul q4 q15 q14
                                  have q62 := Tropic.Step.prod_sign q4 q15 q14 q61 (@Eq.refl (Hy ℝ) q61) false false (Cash.NSARules.nat_nonneg (SlackN 700000000)) (Classical.byContradiction q60)
                                  have q63 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q4 q15)
                                  have q64 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q33
                                  have q65 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                                  have q66 := Tropic.X.NF.scale q4 q15 q17 q34 q34 0 1 0 0 rfl q63 (Tropic.X.NF.atom q4 q15) q65
                                  have q71 := fun (q57 : Tropic.Good q4 false false q17) => have q67 := (Tropic.X.D.good _ _ q15 _ _ _ q66 (Tropic.Step.of_zero _ _ true q57) :); have q68 := (Tropic.X.D.doneNeg _ _ _ _ _
                                    (Tropic.X.D.negate _ _ _ _ _ q67 q40) (Tropic.X.NF.atom q4 q15) q41 :); have q69 := (Tropic.Step.prod_sign _ _ _ q61 rfl _ _ q68 (Classical.byContradiction q60) :);
                                    (Tropic.Step.prod_nz q4 q15 q14 q61 (@Eq.refl (Hy ℝ) q61) q51 q50 (Tropic.Step.sign_zero _ _ q62 q69) :)
                                  have q72 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q4 q15 1 2) q71 q52
                                  have q73 := Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q4 _ 6 q17 597 rfl rfl) _ _ q54 _ _ (@Tropic.spot_intro q4 _ 7 _ 597 rfl rfl) (Tropic.Op.powSplit q4 q15 1 2) q72
                                  have q74 := Tropic.Mag.ofUnit _ _ q21 _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofPow q4 _ q15 _ q53 q18 _ (@Tropic.spot_intro q4 _ 8 q18 597 rfl rfl) 100 rfl q51))
                                  have q75 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q73) _ q74
                                  have q83 := fun (q76 : ¬Tropic.Cmp q4 q13 q17 q15) => have q77 := (Tropic.X.D.small q4 false q17 false q15 q34 (Tropic.X.NF.atom q4 q15) q76 :); have q78 := (Tropic.Step.of_zero _ _ true
                                    (Tropic.X.D.donePos _ _ _ _ q77 q66) :); have q79 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q15 _ _ _ q66 q78) q40 :); have q80 := (Tropic.X.D.doneNeg _ _ _ _ _ q79
                                    (Tropic.X.NF.atom q4 q15) q41 :); have q81 := (Tropic.Step.prod_sign _ _ _ q61 rfl _ _ q80 (Classical.byContradiction q60) :);
                                    (Tropic.Step.prod_nz q4 q15 q14 q61 (@Eq.refl (Hy ℝ) q61) q51 q50 (Tropic.Step.sign_zero _ _ q62 q81) :)
                                  have q84 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 6 q17 597 rfl rfl) _ _ q53 (Classical.byContradiction q83) q71 q22
                                  have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ q21 _ (@Tropic.Mag.strong q4 _ q21 q8 q5 _ q26 q14 _ (@Tropic.spot_intro q4 _ 3 q14 597 rfl rfl) q30 q7) 96) _ q84
                                  have q90 := Tropic.Op.subRow q4 (hnatCast short) (hnatCast cols)
                                  have q91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩)
                                    (⟨1, 0, 0⟩) rfl
                                  have q92 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast short) (nat_lit 1)
                                    (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                  have q93 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q91 q92
                                  have q94 := Tropic.X.NF.sub _ _ _ _ _ _ _ q90 (Tropic.X.NF.atom q4 (hnatCast short)) (Tropic.X.NF.atom q4 (hnatCast cols)) q93
                                  have q96 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                  have q97 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q15 _ _ _ 1 1 q96
                                  have q98 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
                                  have q99 := Tropic.X.NF.mul _ q15 q15 q16 _ _ _ (Tropic.Op.powTwo q4 q15) (Tropic.X.NF.atom q4 q15) (Tropic.X.NF.atom q4 q15) q98
                                  have q100 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q15 _ _ _ 1 2 q96
                                  have q101 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
                                  have q102 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q4 q15 1 2) q66 q99 q101
                                  let q103 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q15 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                  have q104 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q106 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast cols) (nat_lit 1)
                                    (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q103)
                                  have q107 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q103) (@Cash.Proof.leaf (Hy ℝ)
                                    (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))) (@Cash.Proof.leaf (Hy ℝ)
                                    (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast short) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                  have q108 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q106 q107
                                  have q109 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q110 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q109 q92
                                  have q111 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (hnatCast short) (q15 ^ 3 :)) (Tropic.X.NF.atom q4 (hnatCast short)) q102 q110
                                  have q112 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) short_cast)
                                  have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast short) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩)
                                    (⟨0, 1, 0⟩) rfl
                                  have q114 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                                  have q115 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q109 q113 q114
                                  have q116 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q18 _ _ _ q111 q112) q115
                                  have q117 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q15 _ _ _ 3 3 q96
                                  have q118 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
                                  have q119 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q15 _ _ _ 2 1 q96
                                  have q120 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
                                  have q121 := Tropic.X.NF.powStep q4 q34 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q15 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ)
                                    (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q103) (@Tropic.X.NF.powDouble q4 q34 1 q34 _ (@Tropic.X.NF.powFirst q4 q34) q98) q120
                                  have q122 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q15 _ _ _ 6 6 q96
                                  have q123 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
                                  have q124 := Tropic.X.NF.powDouble _ q34 6 _ _ (Tropic.X.NF.powDouble _ q34 3 _ _ q121 q118) q123
                                  have q125 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q15 _ _ _ 12 12 q96
                                  have q126 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
                                  have q127 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q15 _ _ _ 24 1 q96
                                  have q128 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 rfl
                                  let q129 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q15 (nat_lit 24) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                  let q130 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q15 (nat_lit 25) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                  have q131 := Tropic.X.NF.powStep q4 q34 24 q129 q130 (Tropic.X.NF.powDouble _ q34 12 _ _ q124 q126) q128
                                  have q132 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q15 _ _ _ 25 25 q96
                                  have q133 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q132 rfl
                                  have q134 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q15 _ _ _ 50 50 q96
                                  have q135 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 rfl
                                  have q136 := Tropic.X.NF.powDouble _ q34 50 _ _ (Tropic.X.NF.powDouble _ q34 25 _ _ q131 q133) q135
                                  let q137 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q15 (nat_lit 100) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                  have q138 := Tropic.X.NF.powEnd q4 q15 q18 100 q34 q137 rfl (Tropic.X.NF.atom q4 q15) q136
                                  have q139 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q15 (nat_lit 100) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q140 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast cols) (nat_lit 1)
                                    (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                  have q141 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q139 q140
                                  have q142 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (hnatCast cols) q18) (Tropic.X.NF.atom q4 (hnatCast cols)) q138 q141
                                  have q143 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q18) cols_cast)
                                  have q144 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q103) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                    (Hy ℝ) (Tropic.X.NF.setup q4) q15 (nat_lit 100) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                  have q145 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                    (Tropic.X.NF.setup q4) q15 (nat_lit 100) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q103)) (@Cash.Proof.leaf (Hy ℝ)
                                    (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                  have q146 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q144 q145
                                  have q147 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
                                    (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q15 (nat_lit 100) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q103))
                                    (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))) (@Cash.Proof.leaf
                                    (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast short) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                  have q148 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q146 q147
                                  have q149 := Tropic.X.D.plus _ _ _ _ _ _ q116 (Tropic.X.D.good _ _ q18 _ _ _ q142 q143) q148
                                  have q150 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q15 (nat_lit 100) (@Cash.Proof.eps
                                    (Hy ℝ) (Tropic.X.NF.setup q4))))
                                  have q151 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q109 q150
                                  have q152 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q151 q91 q150
                                  have q153 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q152 q113 q150
                                  have q161 := fun (q159 : Tropic.Good q4 false false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q50 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q4 q15 q18 99 rfl) q159)
                                  have q162 := Tropic.spot_intro q4 (({ base := 597, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8) fun h => q14))
                                                                          (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q15) fun h => q16) (Tropic.fork q4 6 (fun h => q17) (Tropic.fork q4 7 (fun h => q15 ^ 3) fun h =>
                                    q18))) } : (Tropic.Basis q4)) :) 8 q18 597 rfl rfl
                                  have q163 := Tropic.spot_intro q4 (({ base := 597, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q8) fun h => q14))
                                                                          (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q15) fun h => q16) (Tropic.fork q4 6 (fun h => q17) (Tropic.fork q4 7 (fun h => q15 ^ 3) fun h =>
                                    q18))) } : (Tropic.Basis q4)) :) 7 (q15 ^ 3 :) 597 rfl rfl
                                  have q169 := fun (q1 : ¬short ≤ cols) => have q89 := (fun (q87 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (hnatCast short) (hnatCast cols))) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q4 _ _ _ _)
                                    (@Tropic.Step.sign_cover q4 _ q87)) :); have q95 := (Tropic.X.D.good _ _ q18 _ _ _ q94 (Classical.byContradiction q89) :); have q158 := (fun (q86 : (¬Tropic.Cmp q4 q13 q18 (q15 ^ 3) :)) =>
                                    have q105 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q102 q86) q104 :); have q154 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q95 q105 q108) q149 q153 :);
                                    have q155 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q4 q15 q18 50 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q154 q138 q139) :); have q156 := (@Iff.mp (Tropic.Good q4 false false q18)
                                    (Tropic.Good q4 false false q15) (Tropic.Step.pow_zero_link q4 q15 q18 99 rfl) q155 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q50 q156 :) :);
                                    have q164 := (Tropic.Mag.weak _ _ _ _ _ _ q162 _ _ q163 (Classical.byContradiction q158) q161 q22 :); have q165 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ q21 _
                                    (@Tropic.Mag.weak q4 _ q21 q13 q14 _ (@Tropic.spot_intro q4 _ 3 q14 597 rfl rfl) q15 _ q53 (Classical.byContradiction q47) q50 q22) 97) _ q164 :); have q166 := (Tropic.Mag.plus _ _ _ _
                                    (Tropic.Mag.plus _ _ _ _ q56 _ q75) _ (Tropic.Mag.plus _ _ _ _ q85 _ q165) :); have q167 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ (@Tropic.spot_intro q4 _ 3 q14 597 rfl rfl) q30 q7 _ q166
                                    (@Tropic.checked q4 _ _ 597 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q167) :)
                                  exact Classical.byContradiction q169))]; (suffices q0 : ∀ (capture : ℕ), @Eq ℕ (@HSub.hSub ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) capture from (by
                                                                               set_option backward.isDefEq.respectTransparency false in
                                                                               have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 short q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                 (@instSubHy._proof_1 ℕ instSubNat short 0) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
                                                                                 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℕ _)) :); have q6 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q4 q3) (fun
                                                                                 (q5 : ShelfModel.Sample) => q0 (q2 q5)) :); (Transfer.doneBase q1 _ q6 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q7 :)
                                                                               exact Transfer.doneClose _ _ q9); intro capture); simp

def off (t : ℕˢ) : ℕˢ :=
  short + 2 * short * t

theorem off_cast (t) :
    (off t:ℝˢ) = (short:ℝˢ) + 2 * short * t := by unfold off; push_cast; rfl

theorem off_short (t) : short ≤ off t := by unfold off; (suffices q0 : ∀ (capture t : ℕ), capture ≤ capture + Nat.cast (nat_lit 2) * capture * t from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                            let q8 := 2 * short * t
                                                            have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 short q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                              (fixed ℕ) _ short _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 short) _
                                                              (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :);
                                                              have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * short) _ (fun i => Nat.cast 2 * q2 i) (@Transfer.Prog.models_empty q1) q9 :); have q20 := (fun
                                                              (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 t q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q4 q10 q5 :);
                                                              have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (2 * short) t) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _
                                                              (fun i => Nat.cast 2 * q2 i * q4 i) q6 q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short q8) _ q13 :);
                                                              have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (short + q8) _ (fun i => q2 i + Nat.cast 2 * q2 i * q4 i) q6 q14 :); have q16 := (Transfer.Prog.tr_readProp _
                                                              (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (fun (q17 : ShelfModel.Sample) => q0 (q2 q17) (q4 q17) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q16 q18) :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                                            exact Transfer.doneClose _ _ q24); clear t; intro capture t); simp
set_option maxHeartbeats 4000000 in
theorem off_room : off rounds ≤ cols := by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := off rounds
                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                            let q6 := Tropic.Step.two q5
                                            let q7 := Tropic.Op.sub q5 (hnatCast q2) (hnatCast cols)
                                            let q8 : (Hy ℝ) := hnatCast short
                                            have q9 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal q2 cols
                                            have q10 := Tropic.X.D.good q5 true q7 false (hnatCast cols) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 (hnatCast cols)) (Cash.NSARules.nat_nonneg cols)
                                            let q11 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                            have q12 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            let q13 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q11
                                            have q15 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q11)
                                            let q17 : (Hy ℝ) := hnatCast rounds
                                            have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q19 := 2 * q8
                                            let q20 := q19 * q17
                                            let q21 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q11
                                            let q22 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q23 := Tropic.Op.scaleMul q5 2 q8 q19 1 2 rfl (Tropic.Op.castRow q5 2)
                                            have q24 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q11
                                            have q25 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q24 rfl
                                            have q26 := Tropic.X.NF.scale q5 q8 q19 q13 q21 0 2 1 0 rfl q23 (Tropic.X.NF.atom q5 q8) q25
                                            have q27 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                            have q28 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q8 _ _ _ 1 q27
                                            have q29 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q28 rfl
                                            have q30 := Tropic.X.NF.mul q5 q19 q17 q20 q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                              (Tropic.X.NF.setup q5)))) q22 (@Eq.refl (Hy ℝ) q20) q26 (Tropic.X.NF.atom q5 q17) q29
                                            have q35 := Tropic.X.D.good q5 true q19 false q8 q13 (Tropic.X.NF.atom q5 q8) (Cash.NSARules.nat_nonneg short)
                                            have q36 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q35 q25) q26
                                            have q37 := Tropic.Step.prod_sign q5 q19 q17 q20 rfl false false q36 (Cash.NSARules.nat_nonneg rounds)
                                            let q40 := Tropic.Step.one q5
                                            have q42 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                            have q43 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q42 rfl
                                            have q44 := Tropic.X.NF.scale q5 q40 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
                                              (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q43
                                            have q47 := fun (q39 : ¬Tropic.Cmp q5 q6 2 q40) => have q41 := (Tropic.X.D.small _ false _ false q40 _ (Tropic.X.NF.one q5) q39 :); have q45 := (Tropic.X.D.donePos _ _ _ _
                                              (Tropic.X.D.scale _ _ _ _ _ _ _ _ q41 q43) q44 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q45) :)
                                            have q50 := fun (q48 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q48)
                                            have q51 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q50
                                            let q52 := Q 509999999
                                            let q54 := Tropic.Step.zero q5
                                            have q56 := fun (q53 : Tropic.Good q5 false false q52) => @Iff.mp (0 < q52) (¬Tropic.Good q5 true true q52) (Tropic.Op.ltNot q5 q54 q52) (@And.left _ _ (@Q_large _))
                                              (Tropic.Step.of_zero q5 q52 true q53)
                                            let q57 := Slack 700000000
                                            let q58 : (Hy ℝ) := hnatCast Current.base
                                            let q59 := q58 ^ 100
                                            let q60 := Tropic.Op.pow q5 q58 1
                                            let q61 := Tropic.Op.mul q5 q17 q17
                                            have q62 := Tropic.spot_intro q5 (({ base := 1207, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q40) (Tropic.fork q5 1 (fun h => q52) fun h => Tropic.Step.cost q5 q52))
                                                                                   (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q57) fun h => q58) (Tropic.fork q5 5 (fun h => q59) fun h => Tropic.Op.pow q5 q58 2))) (Tropic.fork q5 9
                                              (Tropic.fork q5 7 (fun h => q60) (Tropic.fork q5 8 (fun h => q58 ^ 3) fun h => q8)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q19) fun h => q17) (Tropic.fork q5 12 (fun h => q20) fun h =>
                                              q61))) } : (Tropic.Basis q5)) :) 1 q52 1207 rfl rfl
                                            have q63 := Tropic.spot_intro q5 (({ base := 1207, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q40) (Tropic.fork q5 1 (fun h => q52) fun h => Tropic.Step.cost q5 q52))
                                                                                   (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q57) fun h => q58) (Tropic.fork q5 5 (fun h => q59) fun h => Tropic.Op.pow q5 q58 2))) (Tropic.fork q5 9
                                              (Tropic.fork q5 7 (fun h => q60) (Tropic.fork q5 8 (fun h => q58 ^ 3) fun h => q8)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q19) fun h => q17) (Tropic.fork q5 12 (fun h => q20) fun h =>
                                              q61))) } : (Tropic.Basis q5)) :) 2 (Tropic.Step.cost q5 q52) 1207 rfl rfl
                                            let q64 := Tropic.Mag.join q5 q6 q52
                                            have q65 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q64)
                                            have q66 := Tropic.Mag.weak _ _ _ q6 _ _ q62 _ _ q63 (Tropic.Step.cost_lb q5 q52) q56 q65
                                            have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 1207 rfl rfl) (@Tropic.Mag.rightMark q5 _ q6 _ (@Tropic.Mag.rootMark q5 _))) _ q66
                                            have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q40 1207 rfl rfl))) _ q67
                                            have q69 := Tropic.spot_intro q5 (({ base := 1207, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q40) (Tropic.fork q5 1 (fun h => q52) fun h => Tropic.Step.cost q5 q52))
                                                                                   (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q57) fun h => q58) (Tropic.fork q5 5 (fun h => q59) fun h => Tropic.Op.pow q5 q58 2))) (Tropic.fork q5 9
                                              (Tropic.fork q5 7 (fun h => q60) (Tropic.fork q5 8 (fun h => q58 ^ 3) fun h => q8)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q19) fun h => q17) (Tropic.fork q5 12 (fun h => q20) fun h =>
                                              q61))) } : (Tropic.Basis q5)) :) 0 q40 1207 rfl rfl
                                            have q70 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q52 q40) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                            have q71 := Tropic.checked q5 (({ base := 1207, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q40) (Tropic.fork q5 1 (fun h => q52) fun h => Tropic.Step.cost q5 q52))
                                                                                (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q57) fun h => q58) (Tropic.fork q5 5 (fun h => q59) fun h => Tropic.Op.pow q5 q58 2))) (Tropic.fork q5 9
                                              (Tropic.fork q5 7 (fun h => q60) (Tropic.fork q5 8 (fun h => q58 ^ 3) fun h => q8)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q19) fun h => q17) (Tropic.fork q5 12 (fun h => q20) fun h =>
                                              q61))) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 0)))) (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 1207 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1207 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1207 2)) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 1207 1))))))) 1207 rfl rfl
                                            have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ q69 _ _ q62 q70 q51 _ q68 q71
                                            have q73 := @Iff.mp _ (¬Tropic.Cmp q5 q52 q57 q40) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                            have q75 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q77 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q24 rfl
                                            let q82 := q58 ^ 50
                                            have q84 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                              (⟨1, 0, 0⟩) rfl
                                            let q85 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                            let q86 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q85
                                            have q87 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q86
                                            have q88 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q84 q87
                                            have q89 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q58 q57) (Tropic.X.NF.atom q5 q58) (Tropic.X.NF.atom q5 q57) q88
                                            have q90 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q58 q57) base_cast)
                                            have q92 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q94 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q57 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q95 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q93 q94
                                            have q99 := fun (q83 : ¬Tropic.Cmp q5 q6 q57 q58) => have q91 := (Tropic.X.D.small q5 true q57 true q58 q86 (Tropic.X.NF.atom q5 q58) q83 :); have q96 := (Tropic.X.D.plus _ _ _ _ _ _
                                              (Tropic.X.D.negate _ _ _ _ _ q91 q92) (Tropic.X.D.good _ _ q57 _ _ _ q89 q90) q95 :); have q97 := (Tropic.X.D.doneNeg _ _ _ _ _ q96 (Tropic.X.NF.atom q5 q57) q84 :);
                                              (@Iff.mp (0 < q57) (¬Tropic.Good q5 true true q57) (Tropic.Op.ltNot q5 q54 q57) (@And.left _ _ (@Slack_growth _)) q97 :)
                                            have q102 := fun (q100 : Tropic.Good q5 false false q57) => @Iff.mp (0 < q57) (¬Tropic.Good q5 true true q57) (Tropic.Op.ltNot q5 q54 q57) (@And.left _ _ (@Slack_growth _))
                                              (Tropic.Step.of_zero q5 q57 true q100)
                                            have q103 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q58 _ _ _ 2 1 q42
                                            have q104 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
                                            let q105 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                            have q106 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q58 _ _ _ 1 1 q42
                                            have q107 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
                                            have q108 := Tropic.X.NF.powDouble _ q86 1 _ _ (Tropic.X.NF.powFirst q5 q86) q107
                                            have q109 := Tropic.X.NF.powStep q5 q86 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ)
                                              (Tropic.X.NF.setup q5)))) q105 q108 q104
                                            have q110 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q58 _ _ _ 3 3 q42
                                            have q111 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
                                            have q112 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q58 _ _ _ 6 6 q42
                                            have q113 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q112 rfl
                                            have q114 := Tropic.X.NF.powDouble _ q86 6 _ _ (Tropic.X.NF.powDouble _ q86 3 _ _ q109 q111) q113
                                            have q115 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q58 _ _ _ 12 12 q42
                                            have q116 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 rfl
                                            have q117 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q58 _ _ _ 24 1 q42
                                            have q118 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
                                            let q119 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 24) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                            let q120 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 25) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                            have q121 := Tropic.X.NF.powStep q5 q86 24 q119 q120 (Tropic.X.NF.powDouble _ q86 12 _ _ q114 q116) q118
                                            have q122 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q58 _ _ _ 25 25 q42
                                            have q123 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
                                            let q124 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                            have q125 := Tropic.X.NF.powEnd q5 q58 q82 50 q86 q124 rfl (Tropic.X.NF.atom q5 q58) (Tropic.X.NF.powDouble _ q86 25 _ _ q121 q123)
                                            have q126 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q58 _ _ _ 50 50 q42
                                            have q127 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 rfl
                                            let q128 := Tropic.Op.mul q5 q82 q82
                                            have q129 := Tropic.X.NF.mul _ q82 q82 q128 _ _ _ rfl q125 q125 q127
                                            have q130 := Tropic.X.D.good _ true q59 false _ _ q129 (Tropic.Step.square q5 q82 q128 rfl)
                                            have q131 := Tropic.X.D.donePos _ _ _ _ q130 (@Tropic.X.NF.powEnd q5 q58 q59 100 q86 _ rfl (Tropic.X.NF.atom q5 q58) (@Tropic.X.NF.powDouble q5 q86 50 q124 _
                                              (Tropic.X.NF.powDouble _ q86 25 _ _ q121 q123) q127))
                                            have q132 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                              (⟨1, 0, 0⟩) rfl
                                            have q133 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q134 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q132 q133
                                            have q135 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q17 q82) (Tropic.X.NF.atom q5 q17) q125 q134
                                            have q136 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q17 q82) rounds_cast)
                                            have q137 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                              (⟨0, 1, 0⟩) rfl
                                            have q139 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                              (⟨1, 0, 0⟩) rfl
                                            have q140 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 50)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q141 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q139 q140
                                            let q145 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 100) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                            have q146 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q148 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q145 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q152 := fun (q81 : ¬Tropic.Cmp q5 q6 q82 q17) => have q138 := (Tropic.X.D.small q5 true q82 true q17 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                              (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q17) q81 :); have q142 := (Tropic.X.D.plus _ _ _ _ _ _
                                              (Tropic.X.D.negate _ _ _ _ _ q138 q137) (Tropic.X.D.good _ _ q82 _ _ _ q135 q136) q141 :); have q143 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q5 q58 q82 25 rfl)
                                              (Tropic.X.D.doneNeg _ _ _ _ _ q142 q125 q132) :); have q144 := (Tropic.Step.of_zero _ _ true (Tropic.Step.prod_left q5 q82 q82 q128 rfl q143) :); have q147 := (Tropic.X.D.negate _ _ _ _ _
                                              (Tropic.X.D.good _ _ q59 _ _ _ q129 q144) q146 :); have q149 := (Tropic.X.D.doneNeg _ _ _ _ _ q147 (@Tropic.X.NF.powEnd q5 q58 q59 100 q86 _ rfl (Tropic.X.NF.atom q5 q58)
                                              (@Tropic.X.NF.powDouble q5 q86 50 q124 _ (Tropic.X.NF.powDouble _ q86 25 _ _ q121 q123) q127)) q148 :); have q150 := (@Iff.mp (Tropic.Good q5 false false q59) (Tropic.Good q5 false false q58)
                                              (Tropic.Step.pow_zero_link q5 q58 q59 99 rfl) (Tropic.Step.sign_zero _ _ q131 q149) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q102 q150 :)
                                            have q158 := fun (q153 : Tropic.Good q5 false false q82) => have q154 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q5 _ q59 _ q128 _ q129 (@Tropic.Step.of_zero q5 q128 _
                                              (@Tropic.Step.prod_left q5 q82 q82 q128 rfl q153))) q146 :); have q155 := (Tropic.X.D.doneNeg _ _ _ _ _ q154 (@Tropic.X.NF.powEnd q5 q58 q59 100 q86 _ rfl (Tropic.X.NF.atom q5 q58)
                                              (@Tropic.X.NF.powDouble q5 q86 50 q124 _ (Tropic.X.NF.powDouble _ q86 25 _ _ q121 q123) q127)) q148 :); have q156 := (@Iff.mp (Tropic.Good q5 false false q59) (Tropic.Good q5 false false q58)
                                              (Tropic.Step.pow_zero_link q5 q58 q59 99 rfl) (Tropic.Step.sign_zero _ _ q131 q155) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q102 q156 :)
                                            have q159 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q152) q158
                                            have q160 := Tropic.spot_intro q5 (({ base := 1207, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q40) (Tropic.fork q5 1 (fun h => q52) fun h => Tropic.Step.cost q5 q52))
                                                                                    (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q57) fun h => q58) (Tropic.fork q5 5 (fun h => q59) fun h => Tropic.Op.pow q5 q58 2))) (Tropic.fork q5 9
                                              (Tropic.fork q5 7 (fun h => q60) (Tropic.fork q5 8 (fun h => q58 ^ 3) fun h => q8)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q19) fun h => q17) (Tropic.fork q5 12 (fun h => q20) fun h =>
                                              q61))) } : (Tropic.Basis q5)) :) 10 q19 1207 rfl rfl
                                            have q161 := Tropic.spot_intro q5 (({ base := 1207, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q40) (Tropic.fork q5 1 (fun h => q52) fun h => Tropic.Step.cost q5 q52))
                                                                                    (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q57) fun h => q58) (Tropic.fork q5 5 (fun h => q59) fun h => Tropic.Op.pow q5 q58 2))) (Tropic.fork q5 9
                                              (Tropic.fork q5 7 (fun h => q60) (Tropic.fork q5 8 (fun h => q58 ^ 3) fun h => q8)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q19) fun h => q17) (Tropic.fork q5 12 (fun h => q20) fun h =>
                                              q61))) } : (Tropic.Basis q5)) :) 11 q17 1207 rfl rfl
                                            have q162 := Tropic.spot_intro q5 (({ base := 1207, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q40) (Tropic.fork q5 1 (fun h => q52) fun h => Tropic.Step.cost q5 q52))
                                                                                    (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q57) fun h => q58) (Tropic.fork q5 5 (fun h => q59) fun h => Tropic.Op.pow q5 q58 2))) (Tropic.fork q5 9
                                              (Tropic.fork q5 7 (fun h => q60) (Tropic.fork q5 8 (fun h => q58 ^ 3) fun h => q8)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q19) fun h => q17) (Tropic.fork q5 12 (fun h => q20) fun h =>
                                              q61))) } : (Tropic.Basis q5)) :) 12 q20 1207 rfl rfl
                                            have q165 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q102
                                            have q166 := Tropic.spot_intro q5 (({ base := 1207, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q40) (Tropic.fork q5 1 (fun h => q52) fun h => Tropic.Step.cost q5 q52))
                                                                                    (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q57) fun h => q58) (Tropic.fork q5 5 (fun h => q59) fun h => Tropic.Op.pow q5 q58 2))) (Tropic.fork q5 9
                                              (Tropic.fork q5 7 (fun h => q60) (Tropic.fork q5 8 (fun h => q58 ^ 3) fun h => q8)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q19) fun h => q17) (Tropic.fork q5 12 (fun h => q20) fun h =>
                                              q61))) } : (Tropic.Basis q5)) :) 4 q58 1207 rfl rfl
                                            have q167 := Tropic.spot_intro q5 (({ base := 1207, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q40) (Tropic.fork q5 1 (fun h => q52) fun h => Tropic.Step.cost q5 q52))
                                                                                    (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q57) fun h => q58) (Tropic.fork q5 5 (fun h => q59) fun h => Tropic.Op.pow q5 q58 2))) (Tropic.fork q5 9
                                              (Tropic.fork q5 7 (fun h => q60) (Tropic.fork q5 8 (fun h => q58 ^ 3) fun h => q8)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q19) fun h => q17) (Tropic.fork q5 12 (fun h => q20) fun h =>
                                              q61))) } : (Tropic.Basis q5)) :) 5 q59 1207 rfl rfl
                                            have q168 := Tropic.Mag.ofPow _ _ _ _ q166 _ _ q167 _ (@Eq.refl (Hy ℝ) q59) q165
                                            have q169 := Tropic.Mag.ofUnit _ _ q64 _ (Tropic.Mag.negUnit _ _ _ q168)
                                            have q171 := Tropic.Mag.ofUnit _ _ q64 _ (@Tropic.Mag.ofMul q5 _ q58 _ q166 q58 _ q166 _ _ (@Tropic.spot_intro q5 _ 6 _ 1207 rfl rfl) (@Tropic.Op.powTwo q5 q58) (@Tropic.Step.prod_nz q5 q58 q58 _
                                              (@Tropic.Op.powTwo q5 q58) q165 q165))
                                            have q175 := fun (q173 : ¬Tropic.Good q5 true false q57) => @Iff.mp (0 < q57) (¬Tropic.Good q5 true true q57) (Tropic.Op.ltNot q5 q54 q57) (@And.left _ _ (@Slack_growth _))
                                              (Tropic.Step.sign_cover _ _ q173)
                                            let q176 := Tropic.Op.mul q5 q58 q57
                                            have q177 := Tropic.Step.prod_sign q5 q58 q57 q176 (@Eq.refl (Hy ℝ) q176) false false (Cash.NSARules.nat_nonneg (SlackN 700000000)) (Classical.byContradiction q175)
                                            have q178 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q5 q58)
                                            have q179 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q85
                                            have q180 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q179 rfl
                                            have q181 := Tropic.X.NF.scale q5 q58 q60 q86 q86 0 1 0 0 rfl q178 (Tropic.X.NF.atom q5 q58) q180
                                            have q186 := fun (q172 : Tropic.Good q5 false false q60) => have q182 := (Tropic.X.D.good _ _ q58 _ _ _ q181 (Tropic.Step.of_zero _ _ true q172) :); have q183 := (Tropic.X.D.doneNeg _ _ _ _ _
                                              (Tropic.X.D.negate _ _ _ _ _ q182 q92) (Tropic.X.NF.atom q5 q58) q93 :); have q184 := (Tropic.Step.prod_sign _ _ _ q176 rfl _ _ q183 (Classical.byContradiction q175) :);
                                              (Tropic.Step.prod_nz q5 q58 q57 q176 (@Eq.refl (Hy ℝ) q176) q165 q102 (Tropic.Step.sign_zero _ _ q177 q184) :)
                                            have q187 := Tropic.Step.prod_nz q5 q58 q58 (Tropic.Op.pow q5 q58 2) (Tropic.Op.powTwo q5 q58) q165 q165
                                            have q188 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q5 q58 1 2) q186 q187
                                            have q189 := Tropic.spot_intro q5 (({ base := 1207, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q40) (Tropic.fork q5 1 (fun h => q52) fun h => Tropic.Step.cost q5 q52))
                                                                                    (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q57) fun h => q58) (Tropic.fork q5 5 (fun h => q59) fun h => Tropic.Op.pow q5 q58 2))) (Tropic.fork q5 9
                                              (Tropic.fork q5 7 (fun h => q60) (Tropic.fork q5 8 (fun h => q58 ^ 3) fun h => q8)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q19) fun h => q17) (Tropic.fork q5 12 (fun h => q20) fun h =>
                                              q61))) } : (Tropic.Basis q5)) :) 7 q60 1207 rfl rfl
                                            have q190 := Tropic.spot_intro q5 (({ base := 1207, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q40) (Tropic.fork q5 1 (fun h => q52) fun h => Tropic.Step.cost q5 q52))
                                                                                    (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q57) fun h => q58) (Tropic.fork q5 5 (fun h => q59) fun h => Tropic.Op.pow q5 q58 2))) (Tropic.fork q5 9
                                              (Tropic.fork q5 7 (fun h => q60) (Tropic.fork q5 8 (fun h => q58 ^ 3) fun h => q8)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q19) fun h => q17) (Tropic.fork q5 12 (fun h => q20) fun h =>
                                              q61))) } : (Tropic.Basis q5)) :) 6 (Tropic.Op.pow q5 q58 2) 1207 rfl rfl
                                            have q191 := Tropic.spot_intro q5 (({ base := 1207, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q40) (Tropic.fork q5 1 (fun h => q52) fun h => Tropic.Step.cost q5 q52))
                                                                                    (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q57) fun h => q58) (Tropic.fork q5 5 (fun h => q59) fun h => Tropic.Op.pow q5 q58 2))) (Tropic.fork q5 9
                                              (Tropic.fork q5 7 (fun h => q60) (Tropic.fork q5 8 (fun h => q58 ^ 3) fun h => q8)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q19) fun h => q17) (Tropic.fork q5 12 (fun h => q20) fun h =>
                                              q61))) } : (Tropic.Basis q5)) :) 8 (q58 ^ 3 :) 1207 rfl rfl
                                            have q192 := Tropic.Mag.ofMul _ _ _ _ q189 _ _ q190 _ _ q191 (Tropic.Op.powSplit q5 q58 1 2) q188
                                            have q193 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q64 _ q192) 2
                                            have q194 := Tropic.Mag.plus _ _ _ _ q193 _ (@Tropic.Mag.times q5 _ q64 _ (@Tropic.Mag.strong q5 _ q64 q52 q40 _ q69 q57 _ (@Tropic.spot_intro q5 _ 3 q57 1207 rfl rfl) q73 q51) 93)
                                            have q195 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q171 2) _ q194
                                            have q196 := Tropic.Mag.ofUnit _ _ q64 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q17 _ q161 q17 _ q161 q61 _ (@Tropic.spot_intro q5 _ 13 q61 1207 rfl rfl) rfl
                                              (@Tropic.Step.prod_nz q5 q17 q17 q61 rfl q159 q159)))
                                            have q212 := fun (q205 : ¬Tropic.Cmp q5 q6 q60 q58) => have q206 := (Tropic.X.D.small q5 false q60 false q58 q86 (Tropic.X.NF.atom q5 q58) q205 :); have q207 := (Tropic.Step.of_zero _ _ true
                                              (Tropic.X.D.donePos _ _ _ _ q206 q181) :); have q208 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q58 _ _ _ q181 q207) q92 :); have q209 := (Tropic.X.D.doneNeg _ _ _ _ _ q208
                                              (Tropic.X.NF.atom q5 q58) q93 :); have q210 := (Tropic.Step.prod_sign _ _ _ q176 rfl _ _ q209 (Classical.byContradiction q175) :);
                                              (Tropic.Step.prod_nz q5 q58 q57 q176 (@Eq.refl (Hy ℝ) q176) q165 q102 (Tropic.Step.sign_zero _ _ q177 q210) :)
                                            have q213 := Tropic.Mag.weak _ _ _ _ _ _ q189 _ _ q166 (Classical.byContradiction q212) q186 q65
                                            have q219 := Tropic.Op.subRow q5 (hnatCast q2) (hnatCast cols)
                                            have q220 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                              (⟨1, 0, 0⟩) rfl
                                            have q221 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast q2) (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q222 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q220 q221
                                            have q223 := Tropic.X.NF.sub _ _ _ _ _ _ _ q219 (Tropic.X.NF.atom q5 (hnatCast q2)) (Tropic.X.NF.atom q5 (hnatCast cols)) q222
                                            have q226 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q64 _ (@Tropic.Mag.ofUnit q5 _ q64 _ (@Tropic.Mag.ofOne q5 _ _ q69)) 97) _ q169
                                            have q227 := Tropic.Mag.plus _ _ _ _ q226 _ (@Tropic.Mag.plus q5 _ q64 _ q171 _ (Tropic.Mag.ofUnit _ _ q64 _ q192))
                                            have q228 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q64 _ (@Tropic.Mag.strong q5 _ q64 q52 q40 _ q69 q57 _ (@Tropic.spot_intro q5 _ 3 q57 1207 rfl rfl) q73 q51) 96) _ q213
                                            have q230 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q58 _ _ _ 1 2 q42
                                            have q231 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q230 rfl
                                            have q232 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q5 q58 1 2) q181 (@Tropic.X.NF.mul q5 q58 q58 _ q86 q86 _ (Tropic.Op.powTwo q5 q58) (Tropic.X.NF.atom q5 q58)
                                              (Tropic.X.NF.atom q5 q58) q107) q231
                                            have q234 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                              (⟨0, 1, 0⟩) rfl
                                            have q235 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                              (⟨1, 0, 0⟩) rfl
                                            have q236 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q13
                                            have q237 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q235 q236
                                            have q238 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q8 (q58 ^ 3 :)) (Tropic.X.NF.atom q5 q8) q232 q237
                                            have q239 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q8 _) short_cast)
                                            have q240 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                            have q241 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q12 q235 q240
                                            have q242 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q8 _ _ _ q238 q239) q241
                                            have q243 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q11)
                                            have q244 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q235 q243
                                            have q252 := fun (q250 : Tropic.Good q5 false false q59) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q102 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q5 q58 q59 99 rfl) q250)
                                            have q260 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q11)
                                            have q261 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q11) (@Cash.Proof.leaf (Hy ℝ)
                                              (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) (@Cash.Proof.leaf (Hy ℝ)
                                              (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast q2) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q262 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q260 q261
                                            have q264 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q13 q22
                                            have q265 := Tropic.X.NF.add q5 q8 q20 (q8 + q20) q13 q22 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q13 q22) rfl (Tropic.X.NF.atom q5 q8) q30 q264
                                            have q266 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                            have q267 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q266 q221
                                            have q268 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q75 q267 q221
                                            have q269 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (hnatCast q2) (q8 + q20)) (Tropic.X.NF.atom q5 (hnatCast q2)) q265 q268
                                            have q270 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (hnatCast q2) (q8 + q20))) (@Tropic.Op.eqSub q5 _ _) (off_cast rounds)
                                            have q271 := Tropic.X.D.good _ _ q59 _ _ _ q269 (Tropic.Step.of_zero _ _ true q270)
                                            have q272 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast q2) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                              (⟨0, 1, 0⟩) rfl
                                            have q273 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q266 q272 q240
                                            have q274 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q75 q273 q240
                                            have q275 := Tropic.X.NF.powEnd q5 q58 q59 100 q86 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q145) rfl (Tropic.X.NF.atom q5 q58) (@Tropic.X.NF.powDouble q5 q86 50 q124 _
                                              (Tropic.X.NF.powDouble _ q86 25 _ _ q121 q123) q127)
                                            have q276 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q277 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q148 q276
                                            have q278 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (hnatCast cols) q59) (Tropic.X.NF.atom q5 (hnatCast cols)) q275 q277
                                            have q279 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q59) cols_cast)
                                            have q280 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q13 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q145)
                                            have q281 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q13 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q145)) (@Cash.Proof.leaf
                                              (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q282 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q280 q281
                                            have q283 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q13 (@Cash.Proof.leaf (Hy ℝ)
                                              (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q145)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps
                                              (Hy ℝ) (Tropic.X.NF.setup q5))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5)
                                              (hnatCast q2) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                            have q284 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q282 q283
                                            have q285 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q271 q274) (Tropic.X.D.good _ _ q59 _ _ _ q278 q279) q284
                                            have q287 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                            have q288 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast q2) (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q289 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q266 q288
                                            have q290 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q13 (@Cash.Proof.leaf (Hy ℝ)
                                              (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q145)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps
                                              (Hy ℝ) (Tropic.X.NF.setup q5))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast q2) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                              (Tropic.X.NF.setup q5))))
                                            have q291 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q289 q290
                                            have q293 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q145)
                                            have q294 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q75 q293
                                            have q295 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q145)
                                            have q296 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q294 q220 q295
                                            have q297 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q296 q272 q295
                                            have q307 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q64 _ (Tropic.Mag.ofUnit _ _ q64 _ q192) 3) _ (@Tropic.Mag.times q5 _ q64 _ (@Tropic.Mag.strong q5 _ q64 q52 q40 _ q69 q57 _
                                              (@Tropic.spot_intro q5 _ 3 q57 1207 rfl rfl) q73 q51) 190)
                                            have q308 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q64 _ q171 3) _ q307
                                            have q318 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩)
                                              (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                            have q321 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast q2) (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.pre
                                              (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                            have q322 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q11) (@Cash.Proof.leaf (Hy ℝ)
                                              (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) (@Cash.Proof.node (Hy ℝ)
                                              (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                                              (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                              (Tropic.X.NF.setup q5) (hnatCast q2) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                            have q323 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q260 q321 q322
                                            have q324 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q126 rfl
                                            have q325 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                            have q326 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q17 _ _ _ 1 q325
                                            have q327 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q326 rfl
                                            have q328 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q145) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩)
                                              (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                            have q329 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q324 q327 q328
                                            have q330 := Tropic.X.NF.mul _ q82 _ (Tropic.Op.mul q5 q82 (Tropic.Op.sub q5 q17 q82)) _ _ _ rfl q125 q135 q329
                                            have q331 := Tropic.Step.of_zero _ _ true (@Tropic.Step.prod_right q5 q82 _ _ rfl (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q17 q82) rounds_cast))
                                            have q332 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q145
                                            have q333 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q332 rfl
                                            have q334 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 50)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q335 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q334 (@Eq.refl Bool true)
                                            have q336 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q145) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩)
                                              (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                            have q337 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q333 q335 q336
                                            have q338 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q61 _ _ _ q330 q331) q337
                                            have q339 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q17 _ _ _ 1 1 q42
                                            have q340 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q339 rfl
                                            have q341 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                            have q342 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q17 _ _ _ 1 q341
                                            have q343 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q342 rfl
                                            have q344 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1)
                                              (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                              (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q345 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q343 q340 q344
                                            have q346 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q126 rfl
                                            have q347 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q326 rfl
                                            have q348 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q145) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩)
                                              (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                            have q349 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q346 q347 q348
                                            have q350 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q145) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩)
                                              (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q351 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 50)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                            have q352 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q145) (@Cash.Proof.leaf (Hy ℝ)
                                              (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) (@Cash.Proof.leaf (Hy ℝ)
                                              (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 50) (@Cash.Proof.eps (Hy ℝ)
                                              (Tropic.X.NF.setup q5)))))
                                            have q353 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q350 q351 q352
                                            have q354 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q349 q345 q353
                                            have q355 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q5 (Tropic.Op.sub q5 q17 q82) (Tropic.Op.sub q5 q17 q82))
                                            have q356 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q17 q82)) (Tropic.Op.eqSub q5 q17 q82) rounds_cast
                                            have q357 := Tropic.Step.of_zero _ _ true (Tropic.Step.prod_left _ _ _ _ q355 q356)
                                            have q358 := Tropic.X.D.good _ _ q61 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q135 q135 q354) q357
                                            have q359 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                              (⟨0, 1, 0⟩) rfl
                                            have q360 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q146 q359 q240
                                            have q361 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q58 (nat_lit 50)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                            have q362 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q360 q361 q240
                                            have q363 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q145 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q364 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q145) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩)
                                              (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q365 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q363 q364
                                            have q366 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q145) (@Cash.Proof.leaf
                                              (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                            have q367 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q365 q361 q366
                                            have q368 := Tropic.X.D.plus _ _ _ _ _ _ q338 (Tropic.X.D.negate _ _ _ _ _ q358 q362) q367
                                            have q369 := Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q5 _ q61 _ _ (@Tropic.X.D.good q5 _ q61 _ _ _ q269 (Tropic.Step.of_zero _ _ true q270)) q274)
                                              (@Tropic.X.D.good q5 _ q61 _ _ _ q278 q279) q284
                                            have q370 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q148 q236
                                            have q371 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 2) (@Cash.Proof.eps
                                              (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q372 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q13 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                              (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                              (Tropic.X.NF.setup q5) q17 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                            have q373 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q370 q371 q372
                                            have q374 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q13 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ)
                                              (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ)
                                              (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))) (@Cash.Proof.node (Hy ℝ)
                                              (Tropic.X.NF.setup q5) q22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast q2) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                              (Tropic.X.NF.setup q5)))))
                                            have q375 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q373 q374
                                            have q376 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 2)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q377 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q220 q376
                                            have q378 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q75 q377 q376
                                            have q379 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 2)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q380 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q378 q273 q379
                                            have q382 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                              (⟨1, 0, 0⟩) rfl
                                            have q396 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q24 rfl
                                            have q397 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q11 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                            have q403 := Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q5 _ q7 _ _ _ q269 (Tropic.Step.of_zero _ _ true q270)) q274
                                            have q404 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q13 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast q2) (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q405 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q289 q404
                                            have q407 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q75 q276
                                            have q408 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast q2) (nat_lit 1)
                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                            have q409 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q407 q408
                                            have q410 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast cols) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                              (⟨0, 1, 0⟩) rfl
                                            have q411 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast q2) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                              (⟨1, 0, 0⟩) rfl
                                            have q412 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q410 q411 q240
                                            have q417 := fun (q1 : ¬q2 ≤ cols) => have q34 := (fun (q32 : Tropic.Good q5 false false q7) => have q33 := (@Iff.mpr _ (Tropic.Good q5 true true q7) q9 (Tropic.Step.of_zero _ _ true q32) :);
                                              (q1 q33 :) :); have q218 := (fun (q216 : ¬Tropic.Good q5 true false q7) => q1 (@Iff.mpr _ _ q9 (@Tropic.Step.sign_cover q5 q7 q216)) :); have q224 := (Tropic.X.D.good _ _ q59 _ _ _ q223
                                              (Classical.byContradiction q218) :); have q320 := (Tropic.X.D.good _ _ q61 _ _ _ q223 (Classical.byContradiction q218) :); have q393 := (fun (q38 : ¬Tropic.Good q5 false false q8) =>
                                              have q80 := (fun (q74 : Tropic.Good q5 false false q19) => have q76 := (Tropic.X.D.good q5 true q8 true q19 q21 q26 (Tropic.Step.of_zero q5 q19 true q74) :);
                                              have q78 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q76 q77) (Tropic.X.NF.atom q5 q8) q75 :); have q79 := (Tropic.Step.sign_zero q5 q8
                                              (Cash.NSARules.nat_nonneg short) q78 :); (q38 q79 :) :); have q163 := (Tropic.Mag.ofMul _ _ _ _ q160 _ _ q161 _ _ q162 (@Eq.refl (Hy ℝ) q20) (Tropic.Step.prod_nz q5 q19 q17 q20 rfl q80 q159) :);
                                              have q164 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q64 _ q163) 2 :); have q170 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q64 _ (@Tropic.Mag.ofUnit q5 _ q64 _
                                              (@Tropic.Mag.ofOne q5 _ _ q69)) 94) _ (Tropic.Mag.plus _ _ _ _ q164 _ q169) :); have q203 := (fun (q197 : ¬Tropic.Cmp q5 q6 q19 q8) => have q198 := (Tropic.X.D.small q5 false q19 false q8 q13
                                              (Tropic.X.NF.atom q5 q8) q197 :); have q199 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q198 q25) q26 :); have q200 := (Tropic.X.D.good q5 true q8 true q19 q21 q26
                                              (Tropic.Step.of_zero q5 q19 true q199) :); have q201 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q200 q77) (Tropic.X.NF.atom q5 q8) q75 :);
                                              have q202 := (Tropic.Step.sign_zero q5 q8 (Cash.NSARules.nat_nonneg short) q201 :); (q38 q202 :) :); have q204 := (Tropic.Mag.weak _ _ _ _ _ _ q160 _ _
                                              (@Tropic.spot_intro q5 _ 9 q8 1207 rfl rfl) (Classical.byContradiction q203) q80 q65 :); have q214 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q204 2) _
                                              (Tropic.Mag.times _ _ _ _ q213 2) :); have q248 := (fun (q229 : (¬Tropic.Cmp q5 q6 q8 (q58 ^ 3) :)) => have q233 := (Tropic.X.D.small q5 true q8 true (q58 ^ 3 :) q105 q232 q229 :);
                                              have q245 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q233 q234) q242 q244 :); have q246 := (Tropic.X.D.doneNeg _ _ _ _ _ q245 (Tropic.X.NF.atom q5 q8) q75 :);
                                              have q247 := (Tropic.Step.sign_zero q5 q8 (Cash.NSARules.nat_nonneg short) q246 :); (q38 q247 :) :); have q249 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (@Tropic.spot_intro q5 _ 9 q8 1207 rfl rfl) _ _ q191 (Classical.byContradiction q248) q38 q65 :); have q258 := (fun (q225 : Tropic.Cmp q5 q6 q59 q8) =>
                                              have q253 := (Tropic.Mag.weak _ _ _ _ _ _ q167 _ _ (@Tropic.spot_intro q5 _ 9 q8 1207 rfl rfl) q225 q252 q65 :); have q254 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q64 _
                                              (@Tropic.Mag.weak q5 _ q64 q6 q57 _ (@Tropic.spot_intro q5 _ 3 q57 1207 rfl rfl) q58 _ q166 (Classical.byContradiction q99) q102 q65) 97) _ (Tropic.Mag.plus _ _ _ _ q249 _ q253) :);
                                              have q255 := (Tropic.Mag.plus _ _ _ _ q227 _ (Tropic.Mag.plus _ _ _ _ q228 _ q254) :); have q256 := (Tropic.Mag.forceOut _ _ _ _ _ _ q69 _ _
                                              (@Tropic.spot_intro q5 _ 3 q57 1207 rfl rfl) q73 q51 _ q255 (@Tropic.checked q5 _ _ 1207 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q256) :) :);
                                              have q259 := (Tropic.X.D.small q5 true q59 true q8 q13 (Tropic.X.NF.atom q5 q8) q258 :); have q263 := (Tropic.X.D.plus _ _ _ _ _ _ q224 (Tropic.X.D.negate _ _ _ _ _ q259 q12) q262 :);
                                              have q301 := (fun (q215 : ¬Tropic.Cmp q5 q6 q59 q20) => have q286 := (Tropic.X.D.small q5 true q59 true q20 q22 q30 q215 :); have q292 := (Tropic.X.D.plus _ _ _ _ _ _
                                              (Tropic.X.D.negate _ _ _ _ _ q286 q287) q285 q291 :); have q298 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q263 q292 q297) q275 q148 :); have q299 := (@Iff.mp
                                              (Tropic.Good q5 false false q59) (Tropic.Good q5 false false q58) (Tropic.Step.pow_zero_link q5 q58 q59 99 rfl) (Tropic.Step.sign_zero _ _ q131 q298) :); (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q99) q102 q299 :) :); have q302 := (Tropic.Mag.weak _ _ _ _ _ _ q167 _ _ q162 (Classical.byContradiction q301) q252 q65 :); have q303 := (Tropic.Mag.plus _ _ _ _
                                              (@Tropic.Mag.times q5 _ q64 _ (@Tropic.Mag.weak q5 _ q64 q6 q57 _ (@Tropic.spot_intro q5 _ 3 q57 1207 rfl rfl) q58 _ q166 (Classical.byContradiction q99) q102 q65) 94) _ q302 :);
                                              have q306 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q64 _ (@Tropic.Mag.ofUnit q5 _ q64 _ (@Tropic.Mag.ofOne q5 _ _ q69)) 191) _ (@Tropic.Mag.plus q5 _ q64 _ q164 _
                                              (@Tropic.Mag.times q5 _ q64 _ q169 2)) :); have q309 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q64 _ (@Tropic.Mag.weak q5 _ q64 q6 q57 _
                                              (@Tropic.spot_intro q5 _ 3 q57 1207 rfl rfl) q58 _ q166 (Classical.byContradiction q99) q102 q65) 191) _ (@Tropic.Mag.times q5 _ q64 _ q302 2) :); have q315 := (fun
                                              (q305 : Tropic.Cmp q5 q6 q61 q8) => have q310 := (Tropic.Mag.plus _ _ _ _ q309 _ (@Tropic.Mag.plus q5 _ q64 _ (@Tropic.Mag.times q5 _ q64 _ q249 3) _ (@Tropic.Mag.weak q5 _ q64 q6 q61 _
                                              (@Tropic.spot_intro q5 _ 13 q61 1207 rfl rfl) q8 _ (@Tropic.spot_intro q5 _ 9 q8 1207 rfl rfl) q305 (@Tropic.Step.prod_nz q5 q17 q17 q61 rfl q159 q159) q65)) :);
                                              have q311 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q64 _ q196 _ (@Tropic.Mag.plus q5 _ q64 _ (Tropic.Mag.times _ _ _ _ q204 2) _ (@Tropic.Mag.times q5 _ q64 _ q213 3))) _ q310 :);
                                              have q312 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q306 _ q308) _ q311 :); have q313 := (Tropic.Mag.forceOut _ _ _ _ _ _ q69 _ _
                                              (@Tropic.spot_intro q5 _ 3 q57 1207 rfl rfl) q73 q51 _ q312 (@Tropic.checked q5 _ _ 1207 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q313) :) :);
                                              have q316 := (Tropic.X.D.small q5 true q61 true q8 q13 (Tropic.X.NF.atom q5 q8) q315 :); have q386 := (fun (q304 : ¬Tropic.Cmp q5 q6 q61 q20) =>
                                              have q317 := (Tropic.X.D.small q5 true q61 true q20 q22 q30 q304 :); have q319 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q316 q12)
                                              (Tropic.X.D.negate _ _ _ _ _ q317 q287) q318 :); have q381 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q320 q319 q323) (Tropic.X.D.plus _ _ _ _ _ _ q369 q368 q375) q380 :);
                                              have q383 := (Tropic.X.D.doneNeg _ _ _ _ _ q381 (@Tropic.X.NF.mul q5 q17 q17 q61 _ _ _ rfl (Tropic.X.NF.atom q5 q17) (Tropic.X.NF.atom q5 q17) q340) q382 :);
                                              have q384 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q5 q17 q61 rfl) q383 :); (Tropic.Step.prod_nz _ q17 q17 _ (@Eq.refl (Hy ℝ) q61) q159 q159 q384 :) :);
                                              have q387 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 13 q61 1207 rfl rfl) _ _ q162 (Classical.byContradiction q386) (Tropic.Step.prod_nz q5 q17 q17 q61 rfl q159 q159) q65 :);
                                              have q388 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q64 _ q249 2) _ q387 :); have q389 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q196 _ q214) _
                                              (Tropic.Mag.plus _ _ _ _ q303 _ q388) :); have q390 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q170 _ q195) _ q389 :); have q391 := (Tropic.Mag.forceOut _ _ _ _ _ _ q69 _ _
                                              (@Tropic.spot_intro q5 _ 3 q57 1207 rfl rfl) q73 q51 _ q390 (@Tropic.checked q5 _ _ 1207 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q391) :) :);
                                              have q394 := (Tropic.Step.of_zero q5 q8 true (Classical.byContradiction q393) :); have q395 := (Tropic.X.D.good q5 true q19 true q8 q13 (Tropic.X.NF.atom q5 q8) q394 :);
                                              have q398 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q395 q396) q26 q397 :); have q399 := (Tropic.Step.prod_sign q5 q19 q17 q20 rfl true false q398
                                              (Cash.NSARules.nat_nonneg rounds) :); have q401 := (fun (q31 : Tropic.Cmp q5 q6 q7 q20) => Tropic.Step.cmp_link _ _ _ _ q31 q34 (Tropic.Step.sign_zero _ _ q37 q399) :);
                                              have q402 := (Tropic.X.D.small q5 true q7 true q20 q22 q30 q401 :); have q406 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q402 q287) q403 q405 :); have q415 := (fun
                                              (q3 : ¬Tropic.Cmp q5 q6 q7 q8) => have q14 := (Tropic.X.D.small q5 true q7 true q8 q13 (Tropic.X.NF.atom q5 q8) q3 :); have q16 := (Tropic.X.D.plus _ _ _ _ _ _ q10
                                              (Tropic.X.D.negate _ _ _ _ _ q14 q12) q15 :); have q413 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q16 q406 q409) q223 q412 :); (q1 (@Iff.mpr _
                                              (Tropic.Good q5 true true q7) q9 q413) :) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q415) q34 (Classical.byContradiction q393) :)
                                            exact Classical.byContradiction q417)

theorem off_mono {t u} (l : t ≤ u) : off t ≤ off u := by
  unfold off; (suffices q0 : ∀ {t u : ℕ}, t ≤ u → ∀ (capture : ℕ), capture + Nat.cast (nat_lit 2) * capture * t ≤ capture + Nat.cast (nat_lit 2) * capture * u from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q14 := 2 * short
                  let q15 := q14 * t
                  let q24 := q14 * u
                  have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                    have q36 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 u q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ u _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                    ρ.1.2 ≤ ρ.2) _ _ q7 :); have q35 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q33 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q9.stage short q11) =>
                    have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 short) _
                    (@Transfer.Prog.models_push _ _ _ _ _ _ _ q11 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std _ ℕ _)) q12) :); have q18 := (Transfer.Prog.models_push _
                    (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => Nat.cast 2 * q11 i) (@Transfer.Prog.models_empty q9.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run i)) q18
                    (Rep.reidx q3 q9) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q14 t) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i =>
                    Nat.cast 2 * q11 i * q2 (q9.run i)) q16 q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short q15) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                    (short + q15) _ (fun i => q11 i + Nat.cast 2 * q11 i * q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) q22 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q14 u) _
                    (@Transfer.Prog.models_push _ _ _ _ _ u _ _ q18 (@Rep.reidx q1 _ _ u q4 q5 q9)) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i => Nat.cast 2 * q11 i * q4 (q9.run i)) q16 q25 :);
                    have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short q24) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (short + q24) _ (fun i =>
                    q11 i + Nat.cast 2 * q11 i * q4 (q9.run i)) q23 q27 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q28 :); have q31 := (fun (q30 : ShelfModel.Sample) => q0 (q10 q30) (q11 q30) :);
                    (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q29 q31) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q33 :) :); (Transfer.dischargeProof _ _ _ l _ q8 q35 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :)
                  exact Transfer.doneClose _ _ q40); clear t u l; intro t u l capture); gcongr

def past (t) := span short (off t)

theorem past_mono {t u} (l : t ≤ u) : past t ⊆ past u :=
  fun _ m => mem_span.mpr ⟨(mem_span.mp m).1,(mem_span.mp m).2.trans_le (off_mono l)⟩

theorem deck_clear {i} (m : i ∈ deck) (t) : i ∉ past t :=
  fun e => (mem_span.mp m).2.not_ge (mem_span.mp e).1

/-- Permanent bulk. -/
def bulk := oppSet (span 0 (off rounds))

theorem bulk_clear {i} (m : i ∈ bulk) : i ∉ past rounds := by
  rw [bulk,mem_oppSet, mem_span] at m
  exact fun e => m ⟨by (suffices q0 : ∀ (capture : ℕ), ∀ {x5 : Fin capture}, @LE.le ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x5.val from (by
                           set_option backward.isDefEq.respectTransparency false in
                           have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                             (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℕ 0) :);
                             have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                             Fin ρ.2) (HFin cols) _ i _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 cols i) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i =>
                             (q5 i).val) q7 q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => @q0 (q2 (q4.run q13)) (q5 q13) :); (Transfer.doneBase q4.stage _
                             (Transfer.finish _ _ q12 q14) :) :); (Transfer.discharge _ _ Col _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
                             (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                           exact Transfer.doneClose _ _ q20); clear i m e; intro capture i); simp,(mem_span.mp e).2⟩

theorem bulk_out : HFinset.card (oppSet bulk) = off rounds := by
  rw [bulk,oppSet_oppSet,span_card off_room]; (suffices q0 : ∀ (capture : ℕ), ∀ (x2 : ℕ), @Eq ℕ (@HSub.hSub ℕ ℕ ℕ _ (capture + Nat.cast (nat_lit 2) * capture * x2) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) (capture + Nat.cast
                                                 (nat_lit 2) * capture * x2) from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q7 := 2 * short
                                                  have q8 := @instAddHy._proof_1 ℕ instAddNat short (q7 * rounds)
                                                  have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 short q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ q2
                                                    (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 short) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2
                                                    (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                    (fixed ℕ) _ q7 _ (fun i => Nat.cast 2 * q2 i) (@Transfer.Prog.models_empty q1) q10 :); have q22 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 rounds q4) =>
                                                    have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ q4 q11 q5 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                                    (@instMulHy._proof_1 ℕ instMulNat q7 rounds) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q7 * rounds) _ (fun i => Nat.cast 2 * q2 i * q4 i) q9 q13 :);
                                                    have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (off rounds) _ (fun i => q2 i + Nat.cast 2 * q2 i * q4 i) (@Transfer.Prog.models_empty q1)
                                                    (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q14) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q15 (@Transfer.tr_std q1 ℕ 0) :);
                                                    have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat (off rounds) 0) _ q16 :); have q18 := (Transfer.tr_eq _ _ _ (off rounds) _ _ q17
                                                    (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q14) :); have q20 := (fun (q19 : ShelfModel.Sample) => q0 (q2 q19) (q4 q19) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q18 q20) :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :)
                                                  exact Transfer.doneClose _ _ q26); intro capture capture); simp

theorem not_bulk {i} (m : i ∈ deck) : i ∉ bulk :=
  fun h => mem_oppSet.mp h (mem_span.mpr
    ⟨(mem_span.mp m).1,(mem_span.mp m).2.trans_le (off_short rounds)⟩)

def left (t) (p : Pair) := span (off t) (off t + hval (ifst p))
def rhs (t) (p : Pair) := span (off t + short) (off t + short + hval (isnd p))

theorem legal_left : Legal left := by unfold left off; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finset (Fin ρ.1.1.2)) (fun ρ =>
                                        {i | ρ.1.2 ≤ ↑i ∧ ↑i < ρ.2}) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty cols) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
  (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty short) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
  (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (2 * short)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))) (Transfer.Prog.plot_read
  ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read
  ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty short) J_1)
  (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
  (2 * short)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (short + 1)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ =>
  ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin (short + 1))) Size) J_1) ‹Plot x_1›)))))))
theorem legal_rhs : Legal rhs := by unfold rhs off; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finset (Fin ρ.1.1.2)) (fun ρ =>
                                      {i | ρ.1.2 ≤ ↑i ∧ ↑i < ρ.2}) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty cols) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
  (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty short) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
  (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (2 * short)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))) (legal_auto short J_1))))
  (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1)
  (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1)
  (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
  (fixed ℕ) Transfer.Prog.empty short) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (2 * short)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))) (legal_auto short J_1)))) (Transfer.Prog.plot_read
  ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (short + 1)) J_1)
  (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
  ((_ : PUnit.{1}) × Type) (fun ρ => Type)
  (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Size) (HFin (short + 1))) J_1) ‹Plot x_1›)))))))

theorem blocks (t) (p) :
    left t p ⊆ (past (t+1) \ past t) ∧
    rhs t p ⊆ (past (t+1) \ past t) ∧
    (∀ i, i ∈ left t p → i ∉ rhs t p) := by
  unfold past left rhs off
  (suffices q0 : ∀ (capture : ℕ), ∀ (x4 : ℕ), ∀ (x5 : ℕ), ∀ (x6 : @Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x4 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x4 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))), @And
     (∀ ⦃i : Fin capture⦄, (@Membership.mem (Fin capture) (Finset (Fin capture)) _ ({i : Fin capture | x4 + Nat.cast (nat_lit 2) * x4 * x5 ≤ i.val ∧ i.val < x4 + Nat.cast (nat_lit 2) * x4 * x5 + x6.1.val}) i) → @Membership.mem (Fin capture)
     (Finset (Fin capture)) _ (@sdiff (Finset (Fin capture)) (@Finset.instSDiff (Fin capture) (fun a b => Classical.propDecidable (a = b))) (@Finset.filter (Fin capture) (fun (x9 : Fin capture) => @And (x4 ≤ x9.val) (@LT.lt ℕ _ x9.val
     (@HAdd.hAdd ℕ ℕ ℕ _ x4 (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) * x4) (@HAdd.hAdd ℕ ℕ ℕ _ x5 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))))) _ Finset.univ)
     ({i : Fin capture | x4 ≤ i.val ∧ i.val < x4 + Nat.cast (nat_lit 2) * x4 * x5})) i) (@And (∀ ⦃i : Fin capture⦄, (@Membership.mem (Fin capture) (Finset (Fin capture)) _
     ({i : Fin capture | x4 + Nat.cast (nat_lit 2) * x4 * x5 + x4 ≤ i.val ∧ i.val < x4 + Nat.cast (nat_lit 2) * x4 * x5 + x4 + x6.2.val}) i) → @Membership.mem (Fin capture) (Finset (Fin capture)) _ (@sdiff (Finset (Fin capture))
     (@Finset.instSDiff (Fin capture) (fun a b => Classical.propDecidable (a = b))) (@Finset.filter (Fin capture) (fun (x9 : Fin capture) => @And (x4 ≤ x9.val) (@LT.lt ℕ _ x9.val (@HAdd.hAdd ℕ ℕ ℕ _ x4 (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast
     (nat_lit 2) * x4) (@HAdd.hAdd ℕ ℕ ℕ _ x5 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))))) _ Finset.univ) ({i : Fin capture | x4 ≤ i.val ∧ i.val < x4 + Nat.cast (nat_lit 2) * x4 * x5})) i) (∀ (i : Fin capture), (@Membership.mem
     (Fin capture) (Finset (Fin capture)) _ ({i : Fin capture | x4 + Nat.cast (nat_lit 2) * x4 * x5 ≤ i.val ∧ i.val < x4 + Nat.cast (nat_lit 2) * x4 * x5 + x6.1.val}) i) → @Not (@Membership.mem (Fin capture) (Finset (Fin capture)) _
     ({i : Fin capture | x4 + Nat.cast (nat_lit 2) * x4 * x5 + x4 ≤ i.val ∧ i.val < x4 + Nat.cast (nat_lit 2) * x4 * x5 + x4 + x6.2.val}) i))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := short + 1
      let q12 := GermKit.U.standard Type
      have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q30 := 2 * short
      let q31 := q30 * t
      let q32 := short + q31
      let q35 := HFin q9
      let q36 := q32 + hval (ifst p)
      have q49 := fun (q26 : ShelfModel.Stage) => have q47 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q26 q32 q27) => have q45 := (fun (q33 : ShelfModel.Sample → ℕ) (q34 : Rep q26 q36 q33) => have q43 := (fun
        (q37 : ShelfModel.Sample → ℕ) (q38 : Rep q26 cols q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q37 (@Transfer.Prog.models_empty q26) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q32 _ q27 q39 q28 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q36 _ q33 q40 q34 :); have q42 := (Transfer.Prog.fits _ (fun ρ => Finset (Fin ρ.1.1.2)) (fun ρ =>
        {i | ρ.1.2 ≤ i.val ∧ i.val < ρ.2}) _ Mask _ q41 (@Transfer.Prog.rep_readType q26 _ _ _ _ (@Transfer.Prog.models_push q26 (PUnit.{1}) _ q12 _ _ _ _ (@Transfer.Prog.models_empty q26) (@Transfer.Prog.rep_readType q26 _ _ _ _ q39))) :);
        (Transfer.doneBase q26 _ q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℕ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℕ) q45 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℕ) q47 :)
      have q58 := @instAddHy._proof_1 ℕ instAddNat q32 (hval (ifst p))
      let q71 := HFinset Col
      let q72 := span q32 q36
      let q76 := t + 1
      let q77 := q30 * q76
      let q78 := short + q77
      let q79 := span short q78
      let q80 := span short q32
      have q98 := fun (q81 : ShelfModel.Stage) => have q96 := (fun (q82 : ShelfModel.Sample → ℕ) (q83 : Rep q81 short q82) => have q94 := (fun (q84 : ShelfModel.Sample → ℕ) (q85 : Rep q81 q78 q84) => have q92 := (fun
        (q86 : ShelfModel.Sample → ℕ) (q87 : Rep q81 cols q86) => have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q86 (@Transfer.Prog.models_empty q81) q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ short _ q82 q88 q83 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q78 _ q84 q89 q85 :); have q91 := (Transfer.Prog.fits _ (fun ρ => Finset (Fin ρ.1.1.2)) (fun ρ =>
        {i | ρ.1.2 ≤ i.val ∧ i.val < ρ.2}) _ Mask _ q90 (@Transfer.Prog.rep_readType q81 _ _ _ _ (@Transfer.Prog.models_push q81 (PUnit.{1}) _ q12 _ _ _ _ (@Transfer.Prog.models_empty q81) (@Transfer.Prog.rep_readType q81 _ _ _ _ q88))) :);
        (Transfer.doneBase q81 _ q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type ℕ) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type ℕ) q94 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type ℕ) q96 :)
      have q125 := fun (q108 : ShelfModel.Stage) => have q123 := (fun (q109 : ShelfModel.Sample → ℕ) (q110 : Rep q108 short q109) => have q121 := (fun (q111 : ShelfModel.Sample → ℕ) (q112 : Rep q108 q32 q111) => have q119 := (fun
        (q113 : ShelfModel.Sample → ℕ) (q114 : Rep q108 cols q113) => have q115 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q113 (@Transfer.Prog.models_empty q108) q114 :); have q116 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ short _ q109 q115 q110 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ q111 q116 q112 :); have q118 := (Transfer.Prog.fits _ (fun ρ => Finset (Fin ρ.1.1.2)) (fun ρ =>
        {i | ρ.1.2 ≤ i.val ∧ i.val < ρ.2}) _ Mask _ q117 (@Transfer.Prog.rep_readType q108 _ _ _ _ (@Transfer.Prog.models_push q108 (PUnit.{1}) _ q12 _ _ _ _ (@Transfer.Prog.models_empty q108)
        (@Transfer.Prog.rep_readType q108 _ _ _ _ q115))) :); (Transfer.doneBase q108 _ q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q108 Type ℕ) q119 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q108 Type ℕ) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q108 Type ℕ) q123 :)
      let q129 := q79 \ q80
      let q143 := q32 + short
      let q146 := q143 + hval (isnd p)
      have q159 := fun (q140 : ShelfModel.Stage) => have q157 := (fun (q141 : ShelfModel.Sample → ℕ) (q142 : Rep q140 q143 q141) => have q155 := (fun (q144 : ShelfModel.Sample → ℕ) (q145 : Rep q140 q146 q144) => have q153 := (fun
        (q147 : ShelfModel.Sample → ℕ) (q148 : Rep q140 cols q147) => have q149 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ q147 (@Transfer.Prog.models_empty q140) q148 :); have q150 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q143 _ q141 q149 q142 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q146 _ q144 q150 q145 :); have q152 := (Transfer.Prog.fits _ (fun ρ => Finset (Fin ρ.1.1.2)) (fun ρ =>
        {i | ρ.1.2 ≤ i.val ∧ i.val < ρ.2}) _ Mask _ q151 (@Transfer.Prog.rep_readType q140 _ _ _ _ (@Transfer.Prog.models_push q140 (PUnit.{1}) _ q12 _ _ _ _ (@Transfer.Prog.models_empty q140)
        (@Transfer.Prog.rep_readType q140 _ _ _ _ q149))) :); (Transfer.doneBase q140 _ q152 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q140 Type ℕ) q153 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q140 Type ℕ) q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q140 Type ℕ) q157 :)
      have q172 := @instAddHy._proof_1 ℕ instAddNat q143 (hval (isnd p))
      let q185 := span q143 q146
      have q260 := fun (q1 : ShelfModel.Stage) => have q258 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q256 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 short q4) => have q8 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat short 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q4 (@Transfer.Prog.models_empty q1) q5) (@Transfer.tr_std q1 ℕ _)) :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q4 i + 1) (@Transfer.Prog.models_empty q1) q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Size _ (fun i => Fin (q4 i + 1)) (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Size _ (fun i => Fin
        (q4 i + 1)) q13 q11 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :); have q254 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 t q6) => have q253 := (fun (q16 : Reidx q1)
        (q17 : (i : ShelfModel.Sample) → Fin (q4 (q16.run i) + 1) × Fin (q4 (q16.run i) + 1)) (q18 : Rep q16.stage p q17) => have q133 := (fun (q19 : NSA.Obj.El Col) (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → Fin (q2 (q16.run
        (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q16.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx
        (Rep.reidx q3 q16) q20) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Col _ (fun i => Fin (q2 (q16.run (q20.run i))))
        (@Transfer.Prog.models_empty q20.stage) q24 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ (fun i => q4 (q16.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx
        (Rep.reidx q5 q16) q20) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 short) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx (Rep.reidx q5 q16) q20)) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q30 _ (fun i => Nat.cast 2 * q4 (q16.run (q20.run i)))
        (@Transfer.Prog.models_empty q20.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q6 (q16.run (q20.run i))) q52 (Rep.reidx (Rep.reidx q7 q16) q20) :);
        have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q30 t) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q31 _ (fun i => Nat.cast 2 * q4 (q16.run (q20.run i)) * q6 (q16.run
        (q20.run i))) q50 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short q31) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q4 (q16.run
        (q20.run i)) + Nat.cast 2 * q4 (q16.run (q20.run i)) * q6 (q16.run (q20.run i))) q23 q56 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q4 (q16.run (q20.run i)) + 1)
        (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q50 (@Transfer.tr_std _ ℕ _))) :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q35 _ (fun i => Fin (q4 (q16.run (q20.run i)) + 1)) (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q59) :);
        have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q59 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Size _ (fun i => Fin (q4 (q16.run (q20.run i)) + 1)) q60 q61 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj q35 Size) _ p _ (fun i => q17 (q20.run i)) q62 (Rep.reidx q18 q20) :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q35 Size p) _ q63 :);
        have q65 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q35 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q9) (ifst p) (fun i => ⟨PUnit.unit, q4 (q16.run
        (q20.run i)) + 1⟩) (fun i => (q17 (q20.run i)).1) q59 q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q9 (ifst p)) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q4
        (q16.run (q20.run i)) + Nat.cast 2 * q4 (q16.run (q20.run i)) * q6 (q16.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) q56 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (ifst p)) _ (fun i =>
        (q17 (q20.run i)).1.val) q67 q66 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q36 _ (fun i => q4 (q16.run (q20.run i)) + Nat.cast 2 * q4 (q16.run (q20.run i)) * q6 (q16.run (q20.run i)) + (q17
        (q20.run i)).1.val) q57 (Transfer.Prog.rep_read _ _ _ _ _ q58 _ q68) :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q69 :); have q73 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Type)
        (fun ρ => Finset ρ.2) q71 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty Col) q72 (fun i => ⟨PUnit.unit, Fin (q2 (q16.run (q20.run i)))⟩) (fun i =>
        {i_1 | q4 (q16.run (q20.run i)) + Nat.cast 2 * q4 (q16.run (q20.run i)) * q6 (q16.run (q20.run i)) ≤ i_1.val ∧ i_1.val < q4 (q16.run (q20.run i)) + Nat.cast 2 * q4 (q16.run (q20.run i)) * q6 (q16.run (q20.run i)) + (q17
           (q20.run i)).1.val}) q25 q70 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q19 _ q21 q73 q22 :); have q75 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q74 :);
        have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ t _ _ (@Transfer.Prog.models_empty q20.stage)
        (Rep.reidx (Rep.reidx q7 q16) q20)) (@Transfer.tr_std _ ℕ _)) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q6 (q16.run (q20.run i)) + 1) q52 q99 :);
        have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q30 q76) _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q77 _ (fun i => Nat.cast 2 * q4 (q16.run (q20.run i)) * (q6
        (q16.run (q20.run i)) + 1)) q50 q101 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short q77) _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ (fun i => q4
        (q16.run (q20.run i))) q23 (Rep.reidx (Rep.reidx q5 q16) q20) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q78 _ (fun i => q4 (q16.run (q20.run i)) + Nat.cast 2 * q4 (q16.run (q20.run i)) * (q6 (q16.run
        (q20.run i)) + 1)) q104 q103 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q98) _ q105 :); have q107 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q71
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty Col) q79 (fun i => ⟨PUnit.unit, Fin (q2 (q16.run (q20.run i)))⟩) (fun i =>
        {i_1 | q4 (q16.run (q20.run i)) ≤ i_1.val ∧ i_1.val < q4 (q16.run (q20.run i)) + Nat.cast 2 * q4 (q16.run (q20.run i)) * (q6 (q16.run (q20.run i)) + 1)}) q25 q106 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q125) _ (@Transfer.Prog.models_push _ _ _ _ _ q32 _ _ q104 q56) :); have q127 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finset ρ.1.2) q71
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q71 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty Col) q79) q80 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
        (ρ : (_ : PUnit.{1}) × Type) => Finset ρ.2) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin (q2 (q16.run
        (q20.run i))))) {i_1 : Fin (q2 (q16.run (q20.run i))) | q4 (q16.run (q20.run i)) ≤ i_1.val ∧ i_1.val < q4 (q16.run (q20.run i)) + Nat.cast (nat_lit 2) * q4 (q16.run (q20.run i)) * (q6 (q16.run (q20.run i)) + OfNat.ofNat
        (nat_lit 1))}) (fun i => {i_1 | q4 (q16.run (q20.run i)) ≤ i_1.val ∧ i_1.val < q4 (q16.run (q20.run i)) + Nat.cast 2 * q4 (q16.run (q20.run i)) * q6 (q16.run (q20.run i))}) q107 q126 :);
        have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSDiffEl._proof_1 Col q79 q80) _ q127 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q71 _ q129 _ (fun (i : ShelfModel.Sample) => @sdiff (Finset (Fin
        (q2 (q16.run (q20.run i))))) (@Finset.instSDiff (Fin (q2 (q16.run (q20.run i)))) (fun a b => Classical.propDecidable (a = b)))
        ({i_1 | q4 (q16.run (q20.run i)) ≤ i_1.val ∧ i_1.val < q4 (q16.run (q20.run i)) + Nat.cast 2 * q4 (q16.run (q20.run i)) * (q6 (q16.run (q20.run i)) + 1)})
        ({i_1 | q4 (q16.run (q20.run i)) ≤ i_1.val ∧ i_1.val < q4 (q16.run (q20.run i)) + Nat.cast 2 * q4 (q16.run (q20.run i)) * q6 (q16.run (q20.run i))})) q25 q128 :); have q131 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) Col _ q19 _ q21 q130 q22 :); have q132 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q131 :); (Transfer.tr_arrow _ _ _ _ q75 q132 :) :); have q134 := (Transfer.tr_all Col _ (fun ⦃i⦄ => i ∈ q72 → i ∈ q129) (fun
        (i : ShelfModel.Sample) => fun ⦃x42 : Fin (q2 (q16.run i))⦄ => (@Membership.mem (Fin (q2 (q16.run i))) (Finset (Fin (q2 (q16.run i)))) _
        ({i_1 | q4 (q16.run i) + Nat.cast 2 * q4 (q16.run i) * q6 (q16.run i) ≤ i_1.val ∧ i_1.val < q4 (q16.run i) + Nat.cast 2 * q4 (q16.run i) * q6 (q16.run i) + (q17 i).1.val}) x42) → @Membership.mem (Fin (q2 (q16.run i))) (Finset (Fin
        (q2 (q16.run i)))) _ (@sdiff (Finset (Fin (q2 (q16.run i)))) (@Finset.instSDiff (Fin (q2 (q16.run i))) (fun a b => Classical.propDecidable (a = b)))
        ({i_1 | q4 (q16.run i) ≤ i_1.val ∧ i_1.val < q4 (q16.run i) + Nat.cast 2 * q4 (q16.run i) * (q6 (q16.run i) + 1)}) ({i_1 | q4 (q16.run i) ≤ i_1.val ∧ i_1.val < q4 (q16.run i) + Nat.cast 2 * q4 (q16.run i) * q6 (q16.run i)})) x42)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q16))) q133 :); have q203 := (fun (q135 : NSA.Obj.El Col)
        (q136 : Reidx q16.stage) (q137 : (i : ShelfModel.Sample) → Fin (q2 (q16.run (q136.run i)))) (q138 : Rep q136.stage q135 q137) => have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Col _ (fun i => Fin (q2 (q16.run
        (q136.run i)))) (@Transfer.Prog.models_empty q136.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q136.stage) (@Rep.reidx _ _ _ _ _
        (Rep.reidx q3 q16) q136))) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q16.run (q136.run i))) (@Transfer.Prog.models_empty q136.stage) (Rep.reidx (Rep.reidx q3 q16) q136) :);
        have q161 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ (fun i => q4 (q16.run (q136.run i))) (@Transfer.Prog.models_empty q136.stage) (Rep.reidx (Rep.reidx q5 q16) q136) :);
        have q162 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 short) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q136.stage)
        (@Transfer.tr_std _ ℕ _)) (Rep.reidx (Rep.reidx q5 q16) q136)) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q30 _ (fun i => Nat.cast 2 * q4 (q16.run (q136.run i)))
        (@Transfer.Prog.models_empty q136.stage) q162 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q6 (q16.run (q136.run i))) q163 (Rep.reidx (Rep.reidx q7 q16) q136) :);
        have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q30 t) _ q164 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q31 _ (fun i => Nat.cast 2 * q4 (q16.run (q136.run i)) * q6
        (q16.run (q136.run i))) q161 q165 :); have q167 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short q31) _ q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q4
        (q16.run (q136.run i)) + Nat.cast 2 * q4 (q16.run (q136.run i)) * q6 (q16.run (q136.run i))) (@Transfer.Prog.models_empty q136.stage) q167 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ (fun i => q4
        (q16.run (q136.run i))) q168 (Rep.reidx (Rep.reidx q5 q16) q136) :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q32 short) _ q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q143 _ (fun i => q4 (q16.run (q136.run i)) + Nat.cast 2 * q4 (q16.run (q136.run i)) * q6 (q16.run (q136.run i)) + q4 (q16.run (q136.run i))) q160 q170 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q9 _ (fun i => q4 (q16.run (q136.run i)) + 1) (@Transfer.Prog.models_empty q136.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q161
        (@Transfer.tr_std _ ℕ _))) :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Size _ (fun i => Fin (q4 (q16.run (q136.run i)) + 1)) (@Transfer.Prog.models_empty q136.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q173) :); have q175 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q173 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q35 _ (fun i => Fin (q4 (q16.run
        (q136.run i)) + 1)) q174 q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj Size q35) _ p _ (fun i => q17 (q136.run i)) q176 (Rep.reidx q18 q136) :); have q178 := (Transfer.Prog.rep_read _ _ _ _ _
        (@isnd._proof_1 Size q35 p) _ q177 :); have q179 := (@Transfer.Prog.models_push q136.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q35 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q9) (isnd p) (fun i =>
        ⟨PUnit.unit, q4 (q16.run (q136.run i)) + 1⟩) (fun i => (q17 (q136.run i)).2) q173 q178 :); have q180 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q9 (isnd p)) _ q179 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q143 _ (fun i => q4 (q16.run (q136.run i)) + Nat.cast 2 * q4 (q16.run (q136.run i)) * q6 (q16.run (q136.run i)) + q4 (q16.run (q136.run i))) (@Transfer.Prog.models_empty q136.stage) q170 :);
        have q182 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (isnd p)) _ (fun i => (q17 (q136.run i)).2.val) q181 q180 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q146 _ (fun i => q4 (q16.run
        (q136.run i)) + Nat.cast 2 * q4 (q16.run (q136.run i)) * q6 (q16.run (q136.run i)) + q4 (q16.run (q136.run i)) + (q17 (q136.run i)).2.val) q171 (Transfer.Prog.rep_read _ _ _ _ _ q172 _ q182) :);
        have q184 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q159) _ q183 :); have q186 := (@Transfer.Prog.models_push q136.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q71 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q12 Transfer.Prog.empty Col) q185 (fun i => ⟨PUnit.unit, Fin (q2 (q16.run (q136.run i)))⟩) (fun i =>
        {i_1 | q4 (q16.run (q136.run i)) + Nat.cast 2 * q4 (q16.run (q136.run i)) * q6 (q16.run (q136.run i)) + q4 (q16.run (q136.run i)) ≤ i_1.val ∧ i_1.val < q4 (q16.run (q136.run i)) + Nat.cast 2 * q4 (q16.run (q136.run i)) * q6 (q16.run
           (q136.run i)) + q4 (q16.run (q136.run i)) + (q17 (q136.run i)).2.val}) q139 q184 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q135 _ q137 q186 q138 :); have q188 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q187 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q76 _ (fun i => q6 (q16.run (q136.run i)) + 1) q163 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ t _ _ (@Transfer.Prog.models_empty q136.stage) (Rep.reidx (Rep.reidx q7 q16) q136)) (@Transfer.tr_std _ ℕ _))) :);
        have q190 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q30 q76) _ q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q77 _ (fun i => Nat.cast 2 * q4 (q16.run (q136.run i)) * (q6
        (q16.run (q136.run i)) + 1)) q161 q190 :); have q192 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short q77) _ q191 :); have q193 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ (fun i =>
        q4 (q16.run (q136.run i))) q160 (Rep.reidx (Rep.reidx q5 q16) q136) :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q78 _ (fun i => q4 (q16.run (q136.run i)) + Nat.cast 2 * q4 (q16.run (q136.run i)) * (q6
        (q16.run (q136.run i)) + 1)) q193 q192 :); have q195 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q98) _ q194 :); have q196 := (@Transfer.Prog.models_push q136.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q71
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty Col) q79 (fun i => ⟨PUnit.unit, Fin (q2 (q16.run (q136.run i)))⟩) (fun i =>
        {i_1 | q4 (q16.run (q136.run i)) ≤ i_1.val ∧ i_1.val < q4 (q16.run (q136.run i)) + Nat.cast 2 * q4 (q16.run (q136.run i)) * (q6 (q16.run (q136.run i)) + 1)}) q139 q195 :); have q197 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q125) _ (@Transfer.Prog.models_push _ _ _ _ _ q32 _ _ q193 q167) :); have q198 := (@Transfer.Prog.models_push q136.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finset ρ.1.2) q71
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q71 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty Col) q79) q80 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
        (ρ : (_ : PUnit.{1}) × Type) => Finset ρ.2) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin (q2 (q16.run
        (q136.run i))))) {i_1 : Fin (q2 (q16.run (q136.run i))) | q4 (q16.run (q136.run i)) ≤ i_1.val ∧ i_1.val < q4 (q16.run (q136.run i)) + Nat.cast (nat_lit 2) * q4 (q16.run (q136.run i)) * (q6 (q16.run (q136.run i)) + OfNat.ofNat
        (nat_lit 1))}) (fun i => {i_1 | q4 (q16.run (q136.run i)) ≤ i_1.val ∧ i_1.val < q4 (q16.run (q136.run i)) + Nat.cast 2 * q4 (q16.run (q136.run i)) * q6 (q16.run (q136.run i))}) q196 q197 :);
        have q199 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSDiffEl._proof_1 Col q79 q80) _ q198 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q71 _ q129 _ (fun (i : ShelfModel.Sample) => @sdiff (Finset (Fin
        (q2 (q16.run (q136.run i))))) (@Finset.instSDiff (Fin (q2 (q16.run (q136.run i)))) (fun a b => Classical.propDecidable (a = b)))
        ({i_1 | q4 (q16.run (q136.run i)) ≤ i_1.val ∧ i_1.val < q4 (q16.run (q136.run i)) + Nat.cast 2 * q4 (q16.run (q136.run i)) * (q6 (q16.run (q136.run i)) + 1)})
        ({i_1 | q4 (q16.run (q136.run i)) ≤ i_1.val ∧ i_1.val < q4 (q16.run (q136.run i)) + Nat.cast 2 * q4 (q16.run (q136.run i)) * q6 (q16.run (q136.run i))})) q139 q199 :); have q201 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) Col _ q135 _ q137 q200 q138 :); have q202 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q201 :); (Transfer.tr_arrow _ _ _ _ q188 q202 :) :); have q204 := (Transfer.tr_all Col _ (fun ⦃i⦄ => i ∈ q185 → i ∈ q129)
        (fun (i : ShelfModel.Sample) => fun ⦃x49 : Fin (q2 (q16.run i))⦄ => (@Membership.mem (Fin (q2 (q16.run i))) (Finset (Fin (q2 (q16.run i)))) _
        ({i_1 | q4 (q16.run i) + Nat.cast 2 * q4 (q16.run i) * q6 (q16.run i) + q4 (q16.run i) ≤ i_1.val ∧ i_1.val < q4 (q16.run i) + Nat.cast 2 * q4 (q16.run i) * q6 (q16.run i) + q4 (q16.run i) + (q17 i).2.val}) x49) → @Membership.mem
        (Fin (q2 (q16.run i))) (Finset (Fin (q2 (q16.run i)))) _ (@sdiff (Finset (Fin (q2 (q16.run i)))) (@Finset.instSDiff (Fin (q2 (q16.run i))) (fun a b => Classical.propDecidable (a = b)))
        ({i_1 | q4 (q16.run i) ≤ i_1.val ∧ i_1.val < q4 (q16.run i) + Nat.cast 2 * q4 (q16.run i) * (q6 (q16.run i) + 1)}) ({i_1 | q4 (q16.run i) ≤ i_1.val ∧ i_1.val < q4 (q16.run i) + Nat.cast 2 * q4 (q16.run i) * q6 (q16.run i)})) x49)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (Rep.reidx q3 q16))) q203 :); have q246 := (fun (q205 : NSA.Obj.El Col) (q206 : Reidx q16.stage)
        (q207 : (i : ShelfModel.Sample) → Fin (q2 (q16.run (q206.run i)))) (q208 : Rep q206.stage q205 q207) => have q209 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Col _ (fun i => Fin (q2 (q16.run (q206.run i))))
        (@Transfer.Prog.models_empty q206.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q206.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q16) q206))) :);
        have q210 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q16.run (q206.run i))) (@Transfer.Prog.models_empty q206.stage) (Rep.reidx (Rep.reidx q3 q16) q206) :);
        have q211 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ (fun i => q4 (q16.run (q206.run i))) (@Transfer.Prog.models_empty q206.stage) (Rep.reidx (Rep.reidx q5 q16) q206) :);
        have q212 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 short) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q206.stage)
        (@Transfer.tr_std _ ℕ _)) (Rep.reidx (Rep.reidx q5 q16) q206)) :); have q213 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q30 _ (fun i => Nat.cast 2 * q4 (q16.run (q206.run i)))
        (@Transfer.Prog.models_empty q206.stage) q212 :); have q214 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q6 (q16.run (q206.run i))) q213 (Rep.reidx (Rep.reidx q7 q16) q206) :);
        have q215 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q30 t) _ q214 :); have q216 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q31 _ (fun i => Nat.cast 2 * q4 (q16.run (q206.run i)) * q6
        (q16.run (q206.run i))) q211 q215 :); have q217 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short q31) _ q216 :); have q218 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q4
        (q16.run (q206.run i)) + Nat.cast 2 * q4 (q16.run (q206.run i)) * q6 (q16.run (q206.run i))) q210 q217 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q4 (q16.run (q206.run i)) + 1)
        (@Transfer.Prog.models_empty q206.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q211 (@Transfer.tr_std _ ℕ _))) :);
        have q220 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ q35 _ (fun i => Fin (q4 (q16.run (q206.run i)) + 1)) (@Transfer.Prog.models_empty q206.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q219) :);
        have q221 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q219 :); have q222 := (Transfer.Prog.models_push _ (fun ρ => Type) q12 _ Size _ (fun i => Fin (q4 (q16.run (q206.run i)) + 1)) q220 q221 :);
        have q223 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj q35 Size) _ p _ (fun i => q17 (q206.run i)) q222 (Rep.reidx q18 q206) :); have q224 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ifst._proof_1 q35 Size p) _ q223 :); have q225 := (@Transfer.Prog.models_push q206.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q35 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q9) (ifst p) (fun i =>
        ⟨PUnit.unit, q4 (q16.run (q206.run i)) + 1⟩) (fun i => (q17 (q206.run i)).1) q219 q224 :); have q226 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q9 (ifst p)) _ q225 :); have q227 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q32 _ (fun i => q4 (q16.run (q206.run i)) + Nat.cast 2 * q4 (q16.run (q206.run i)) * q6 (q16.run (q206.run i))) (@Transfer.Prog.models_empty q206.stage) q217 :); have q228 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (hval (ifst p)) _ (fun i => (q17 (q206.run i)).1.val) q227 q226 :); have q229 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q36 _ (fun i => q4 (q16.run (q206.run i)) + Nat.cast 2 * q4 (q16.run
        (q206.run i)) * q6 (q16.run (q206.run i)) + (q17 (q206.run i)).1.val) q218 (Transfer.Prog.rep_read _ _ _ _ _ q58 _ q228) :); have q230 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q229 :);
        have q231 := (@Transfer.Prog.models_push q206.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q71 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty Col) q72 (fun i => ⟨PUnit.unit, Fin (q2 (q16.run
        (q206.run i)))⟩) (fun i => {i_1 | q4 (q16.run (q206.run i)) + Nat.cast 2 * q4 (q16.run (q206.run i)) * q6 (q16.run (q206.run i)) ≤ i_1.val ∧ i_1.val < q4 (q16.run (q206.run i)) + Nat.cast 2 * q4 (q16.run (q206.run i)) * q6 (q16.run
                                      (q206.run i)) + (q17 (q206.run i)).1.val}) q209 q230 :); have q232 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q205 _ q207 q231 q208 :); have q233 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q232 :); have q234 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Size q35 p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _ _ _ q12 _ q35 _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q12 _ _ _ _ (@Transfer.Prog.models_empty q206.stage) q221) q221) (Rep.reidx q18 q206)) :); have q235 := (@Transfer.Prog.models_push q206.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q35
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q9) (isnd p) (fun i => ⟨PUnit.unit, q4 (q16.run (q206.run i)) + 1⟩) (fun i => (q17 (q206.run i)).2) q219 q234 :);
        have q236 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q9 (isnd p)) _ q235 :); have q237 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q143 _ (fun i => q4 (q16.run (q206.run i)) + Nat.cast 2 * q4 (q16.run
        (q206.run i)) * q6 (q16.run (q206.run i)) + q4 (q16.run (q206.run i))) (@Transfer.Prog.models_empty q206.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q32 short) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q227 (Rep.reidx (Rep.reidx q5 q16) q206))) :); have q238 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (isnd p)) _ (fun i => (q17 (q206.run i)).2.val) q237 q236 :);
        have q239 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q143 _ (fun i => q4 (q16.run (q206.run i)) + Nat.cast 2 * q4 (q16.run (q206.run i)) * q6 (q16.run (q206.run i)) + q4 (q16.run (q206.run i))) q210
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q32 short) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q227 (Rep.reidx (Rep.reidx q5 q16) q206))) :); have q240 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q146 _ (fun i => q4 (q16.run (q206.run i)) + Nat.cast 2 * q4 (q16.run (q206.run i)) * q6 (q16.run (q206.run i)) + q4 (q16.run (q206.run i)) + (q17 (q206.run i)).2.val) q239
        (Transfer.Prog.rep_read _ _ _ _ _ q172 _ q238) :); have q241 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q159) _ q240 :); have q242 := (@Transfer.Prog.models_push q206.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        Finset ρ.2) q71 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty Col) q185 (fun i => ⟨PUnit.unit, Fin (q2 (q16.run (q206.run i)))⟩) (fun i =>
        {i_1 | q4 (q16.run (q206.run i)) + Nat.cast 2 * q4 (q16.run (q206.run i)) * q6 (q16.run (q206.run i)) + q4 (q16.run (q206.run i)) ≤ i_1.val ∧ i_1.val < q4 (q16.run (q206.run i)) + Nat.cast 2 * q4 (q16.run (q206.run i)) * q6 (q16.run
           (q206.run i)) + q4 (q16.run (q206.run i)) + (q17 (q206.run i)).2.val}) q209 q241 :); have q243 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Col _ q205 _ q207 q242 q208 :); have q244 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q243 :); (Transfer.tr_arrow _ _ _ _ q233 (Transfer.tr_not _ _ q244) :) :); have q247 := (Transfer.tr_all Col _ (fun i => i ∈ q72 → i ∉ q185) (fun (i : ShelfModel.Sample) => fun (x51 : Fin (q2 (q16.run i))) =>
        (@Membership.mem (Fin (q2 (q16.run i))) (Finset (Fin (q2 (q16.run i)))) _ ({i_1 | q4 (q16.run i) + Nat.cast 2 * q4 (q16.run i) * q6 (q16.run i) ≤ i_1.val ∧ i_1.val < q4 (q16.run i) + Nat.cast 2 * q4 (q16.run i) * q6
                                                                                      (q16.run i) + (q17 i).1.val}) x51) → @Not (@Membership.mem (Fin (q2 (q16.run i))) (Finset (Fin (q2 (q16.run i)))) _
        ({i_1 | q4 (q16.run i) + Nat.cast 2 * q4 (q16.run i) * q6 (q16.run i) + q4 (q16.run i) ≤ i_1.val ∧ i_1.val < q4 (q16.run i) + Nat.cast 2 * q4 (q16.run i) * q6 (q16.run i) + q4 (q16.run i) + (q17 i).2.val}) x51))
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (Rep.reidx q3 q16))) q246 :); have q248 := (Transfer.tr_and _ _ _ _ q134
        (Transfer.tr_and _ _ _ _ q204 q247) :); have q251 := (fun (q249 : ShelfModel.Sample) => q0 (q2 (q16.run q249)) (q4 (q16.run q249)) (q6 (q16.run q249)) (q17 q249) :); (Transfer.doneBase q16.stage _
        (Transfer.finish _ _ q248 q251) :) :); (Transfer.discharge _ _ Pair _ _ q15 q253 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q254 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q256 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q258 :)
      exact Transfer.doneClose _ _ q260); clear t p; intro capture capture t p); simp [mul_add]; refine ⟨?_, ?_, ?_⟩ <;> intro <;> omega

theorem blocks_card {t} (l : t < rounds) (p) :
    HFinset.card (left t p) = hval (ifst p) ∧ HFinset.card (rhs t p) = hval (isnd p) := by
  have a : off t + hval (ifst p) ≤ off (t+1) ∧
      off t + short + hval (isnd p) ≤ off (t+1) := by
    unfold off; (suffices q0 : ∀ (capture : ℕ), ∀ {x5 : ℕ}, ∀ (x6 : @Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))), @And
                   (@LE.le ℕ _ (capture + Nat.cast (nat_lit 2) * capture * x5 + x6.1.val) (@HAdd.hAdd ℕ ℕ ℕ _ capture (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) * capture) (@HAdd.hAdd ℕ ℕ ℕ _ x5 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))))
                   (@LE.le ℕ _ (capture + Nat.cast (nat_lit 2) * capture * x5 + capture + x6.2.val) (@HAdd.hAdd ℕ ℕ ℕ _ capture (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) * capture) (@HAdd.hAdd ℕ ℕ ℕ _ x5 (@OfNat.ofNat ℕ
                   (nat_lit 1) One.toOfNat1))))) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q7 := short + 1
                    have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q17 := 2 * short
                    let q18 := q17 * t
                    let q19 := short + q18
                    let q20 := HFin q7
                    have q21 := @instAddHy._proof_1 ℕ instAddNat q19 (hval (ifst p))
                    let q39 := q17 * (t + 1)
                    let q47 := short + q39
                    let q50 := q19 + short
                    have q51 := @instAddHy._proof_1 ℕ instAddNat q50 (hval (isnd p))
                    have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 short q2) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short 1) _
                      (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℕ _)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                      ℕ) (fixed ℕ) _ q7 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                      (GermKit.U.standard Type) _ Size _ (fun i => Fin (q2 i + 1)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Size _ (fun i => Fin
                      (q2 i + 1)) q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q11 :); have q69 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 t q4) => have q68 := (fun (q13 : Reidx q1)
                      (q14 : (i : ShelfModel.Sample) → Fin (q2 (q13.run i) + 1) × Fin (q2 (q13.run i) + 1)) (q15 : Rep q13.stage p q14) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ (fun i => q2 (q13.run i))
                      (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 short) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                      (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx q3 q13)) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _
                      (fun i => Nat.cast 2 * q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q4 (q13.run i)) q24 (Rep.reidx q5 q13) :);
                      have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q17 t) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i => Nat.cast 2 * q2 (q13.run i) * q4
                      (q13.run i)) q22 q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short q18) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q19 _ (fun i => q2
                      (q13.run i) + Nat.cast 2 * q2 (q13.run i) * q4 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 (q13.run i) + 1)
                      (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q22 (@Transfer.tr_std _ ℕ _))) :);
                      have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => Fin (q2 (q13.run i) + 1)) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q30) :);
                      have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Size _ (fun i => Fin (q2 (q13.run i) + 1)) q31 (@Transfer.Prog.rep_readType _ _ _ _ _ q30) :);
                      have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj q20 Size) _ p _ q14 q32 q15 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q20 Size p) _ q33 :);
                      have q35 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q7) (ifst p) (fun i => ⟨PUnit.unit, q2
                      (q13.run i) + 1⟩) (fun i => (q14 i).1) q30 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 (ifst p)) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval
                      (ifst p)) _ (fun i => (q14 i).1.val) q29 q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q19 + hval (ifst p)) _ (fun i => q2 (q13.run i) + Nat.cast 2 * q2 (q13.run i) * q4
                      (q13.run i) + (q14 i).1.val) (@Transfer.Prog.models_empty q13.stage) (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q37) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q4 (q13.run i))
                      (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q5 q13) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q40 (@Transfer.tr_std q13.stage ℕ 1) :);
                      have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (t + 1) _ (fun i => q4 (q13.run i) + 1) q24 q42 :);
                      have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q17 (t + 1)) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q39 _ (fun i => Nat.cast 2 * q2 (q13.run i) * (q4
                      (q13.run i) + 1)) q22 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short q39) _ q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q47 _ (fun i => q2
                      (q13.run i) + Nat.cast 2 * q2 (q13.run i) * (q4 (q13.run i) + 1)) q38 q46 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q48 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
                      (@instAddHy._proof_1 ℕ instAddNat q19 short) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q29 (Rep.reidx q3 q13)) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q50 _ (fun i => q2
                      (q13.run i) + Nat.cast 2 * q2 (q13.run i) * q4 (q13.run i) + q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Size _
                      (fun i => Fin (q2 (q13.run i) + 1)) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q30) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _
                      (fun i => Fin (q2 (q13.run i) + 1)) q54 (@Transfer.Prog.rep_readType _ _ _ _ _ q30) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj Size q20) _ p _ q14 q55 q15 :);
                      have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Size q20 p) _ q56 :); have q58 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q20 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                      ℕ) (fixed ℕ) Transfer.Prog.empty q7) (isnd p) (fun i => ⟨PUnit.unit, q2 (q13.run i) + 1⟩) (fun i => (q14 i).2) q30 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 (isnd p)) _ q58 :);
                      have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (isnd p)) _ (fun i => (q14 i).2.val) q53 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q50 + hval (isnd p)) _
                      (fun i => q2 (q13.run i) + Nat.cast 2 * q2 (q13.run i) * q4 (q13.run i) + q2 (q13.run i) + (q14 i).2.val) (@Transfer.Prog.models_empty q13.stage) (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q60) :);
                      have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q47 _ (fun i => q2 (q13.run i) + Nat.cast 2 * q2 (q13.run i) * (q4 (q13.run i) + 1)) q61 q46 :); have q63 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                      ρ.1.2 ≤ ρ.2) _ _ q62 :); have q66 := (fun (q64 : ShelfModel.Sample) => @q0 (q2 (q13.run q64)) (q4 (q13.run q64)) (q14 q64) :); have q67 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q49 q63) q66 :);
                      (Transfer.doneBase q13.stage _ q67 :) :); (Transfer.discharge _ _ Pair _ _ q12 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q69 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q71 :)
                    exact Transfer.doneClose _ _ q73); clear t l p; intro capture t p); simp [mul_add]; omega
  have b : off (t+1) ≤ cols := (off_mono (by (suffices q0 : ∀ {x5 : ℕ}, ∀ (capture : ℕ), (x5 < capture) → @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x5 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) capture from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                                                   (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 rounds q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                   (fixed ℕ) _ rounds _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q19 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2
                                                   (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                                   have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (@instAddHy._proof_1 ℕ instAddNat t 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (t + 1) _ (fun i => q2 (q9.run i) + 1)
                                                   (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rounds _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :);
                                                   have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 _ (q10 q17)) :);
                                                   (Transfer.doneBase q9.stage _ q18 :) :); (Transfer.dischargeProof _ _ _ l _ q8 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                                 exact Transfer.doneClose _ _ q24); clear t l a; intro t capture l); omega)).trans off_room
  rw [left,rhs,span_card (a.1.trans b),span_card (a.2.trans b)]
  (suffices q0 : ∀ (capture : ℕ), ∀ {x7 : ℕ}, ∀ (x8 : @Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))), capture + Nat.cast
     (nat_lit 2) * capture * x7 + x8.1.val - (capture + Nat.cast (nat_lit 2) * capture * x7) = x8.1.val ∧ capture + Nat.cast (nat_lit 2) * capture * x7 + capture + x8.2.val - (capture + Nat.cast
     (nat_lit 2) * capture * x7 + capture) = x8.2.val from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := short + 1
      let q16 := HFin q7
      let q17 := hval (ifst p)
      have q18 := @instSubHy._proof_1 ℕ instSubNat (off t + q17) (off t)
      have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q20 := 2 * short
      let q41 := off t + short
      let q42 := hval (isnd p)
      have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 short q2) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short 1) _
        (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℕ _)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q7 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Size _ (fun i => Fin (q2 i + 1)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Size _ (fun i => Fin (q2 i + 1)) q10 q9 :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q11 :); have q62 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 t q4) => have q61 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Fin (q2
        (q13.run i) + 1) × Fin (q2 (q13.run i) + 1)) (q15 : Rep q13.stage p q14) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ short _ (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage)
        (Rep.reidx q3 q13) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 short) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q13.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx q3 q13)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => Nat.cast 2 * q2 (q13.run i))
        (@Transfer.Prog.models_empty q13.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q4 (q13.run i)) q23 (Rep.reidx q5 q13) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat q20 t) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q20 * t) _ (fun i => Nat.cast 2 * q2 (q13.run i) * q4 (q13.run i)) q21 q25 :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short (q20 * t)) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (off t) _ (fun i => q2 (q13.run i) + Nat.cast 2 * q2
        (q13.run i) * q4 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 (q13.run i) + 1) (@Transfer.Prog.models_empty q13.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat short 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q21 (@Transfer.tr_std _ ℕ _))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q16 _ (fun i => Fin (q2 (q13.run i) + 1)) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q29) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Size _ (fun i => Fin (q2 (q13.run i) + 1)) q30 (@Transfer.Prog.rep_readType _ _ _ _ _ q29) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj q16 Size) _ p _ q14 q31 q15 :);
        have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q16 Size p) _ q32 :); have q34 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty q7) (ifst p) (fun i => ⟨PUnit.unit, q2 (q13.run i) + 1⟩) (fun i => (q14 i).1) q29 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 (ifst p)) _ q34 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => (q14 i).1.val) q28 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (off t) q17) _ q36 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (off t + q17) _ (fun i => q2 (q13.run i) + Nat.cast 2 * q2 (q13.run i) * q4 (q13.run i) + (q14 i).1.val) (@Transfer.Prog.models_empty q13.stage) q37 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (off t) _ (fun i => q2 (q13.run i) + Nat.cast 2 * q2 (q13.run i) * q4 (q13.run i)) q38 q27 :); have q40 := (Transfer.tr_eq _ _ _ q17 _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q39) q35 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (off t) short) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q28 (Rep.reidx q3 q13)) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q41 _ (fun i => q2 (q13.run i) + Nat.cast 2 * q2 (q13.run i) * q4 (q13.run i) + q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) q43 :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Size _ (fun i => Fin (q2 (q13.run i) + 1)) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q29) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => Fin (q2 (q13.run i) + 1)) q45 (@Transfer.Prog.rep_readType _ _ _ _ _ q29) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 × ρ.2) (ProdObj Size q16) _ p _ q14 q46 q15 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Size q16 p) _ q47 :); have q49 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q16
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q7) (isnd p) (fun i => ⟨PUnit.unit, q2 (q13.run i) + 1⟩) (fun i => (q14 i).2) q29 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7
        (isnd p)) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q42 _ (fun i => (q14 i).2.val) q44 q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q41 q42) _ q51 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q41 + q42) _ (fun i => q2 (q13.run i) + Nat.cast 2 * q2 (q13.run i) * q4 (q13.run i) + q2 (q13.run i) + (q14 i).2.val)
        (@Transfer.Prog.models_empty q13.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q41 _ (fun i => q2 (q13.run i) + Nat.cast 2 * q2 (q13.run i) * q4 (q13.run i) + q2 (q13.run i)) q53 q43 :);
        have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat (q41 + q42) q41) _ q54 :); have q56 := (Transfer.tr_and _ _ _ _ q40 (Transfer.tr_eq _ _ _ q42 _ _ q55 q50) :); have q59 := (fun
        (q57 : ShelfModel.Sample) => @q0 (q2 (q13.run q57)) (q4 (q13.run q57)) (q14 q57) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q56 q59) :) :); (Transfer.discharge _ _ Pair _ _ q12 q61 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q64 :)
      exact Transfer.doneClose _ _ q66); clear t l p a b; intro capture t p); omega
