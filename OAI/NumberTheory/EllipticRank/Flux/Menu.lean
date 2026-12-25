-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Rated

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

/-- Word of tests; repetitions allowed. -/
abbrev Menu (p : Job m) := (Page ⟶ᵢ p.tests).El

namespace Menu
variable (d : Menu p)

/-- Common normalization. -/
def denom := Scale.sum fun i => p.target (d i)

/-- Aggregate cost of test cuts. -/
def testCost (a : p.Seat) (U : a.X.Sub) :=
  Scale.sum fun i => charge m (a.test (d i) U)

/-- Aggregate rebate. -/
def rate := Scale.sum fun i => p.rate (d i)

/-- Guard score. -/
def B (a : p.Seat) (U : a.X.Sub) : z.G.R :=
  -a.deficit U / d.denom

/-- Test score. -/
def D (a : p.Seat) (U : a.X.Sub) :=
  (Scale.sum fun i => a.price (d i) U) / d.denom

theorem legal_denom : Legal (@denom z _ m p) := by unfold denom; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Scale.legal_sum J) (legal_auto Page J)) (plot_proof fun i => instSmallGPage)) (plot_fun fun J_1 r x_1 a =>
  Plot.app (legal_target p J_1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto Page J_1)) (legal_auto p.tests J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
  (plot_id J_1)))) ‹Plot x_1›))
theorem legal_rate : Legal (@rate z _ m p) := by unfold rate; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Scale.legal_sum J) (legal_auto Page J)) (plot_proof fun i => instSmallGPage)) (plot_fun fun J_1 r x_1 a =>
  Plot.app (Job.legal_rate p J_1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto Page J_1)) (legal_auto p.tests J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
  (plot_id J_1)))) ‹Plot x_1›))
theorem legal_testCost : Legal (@testCost z _ m p) := by unfold testCost; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Scale.legal_sum J_2)
                                                           (legal_auto Page J_2)) (plot_proof fun i => instSmallGPage)) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (legal_charge J_3) (Plot.app (Plot.app (Seat.legal_src p J_3)
  (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_3) (legal_auto Page J_3))
  (legal_auto p.tests J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›))) (Plot.app (Plot.app (Plot.app
  (Seat.legal_test J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_3) (legal_auto Page J_3))
  (legal_auto p.tests J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›)) (Plot.app
  (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))

/-- A page sandwich. -/
theorem page_squeeze (f : Page → z.G.R) (hf : Legal f) :
    ∃ i j : Page, tier z 19 * f i ≤ Scale.sum f ∧ Scale.sum f ≤ tier z 19 * f j := by
  have := Scale.Small.testable z.G Page
  obtain ⟨i, hi⟩ := hf.exists_min
  obtain ⟨j, hj⟩ := hf.exists_max
  refine ⟨i,j,?_,?_⟩
  · rw [← page_tier, ← Scale.sum_const]
    exact Scale.sum_mono (by exact fun I => plot_fun fun J r x a => legal_auto (f i) J) hf hi
  · rw [← page_tier, ← Scale.sum_const]
    exact Scale.sum_mono hf (by exact fun I => plot_fun fun J r x a => legal_auto (f j) J) hj

theorem denom_size :
    0 < d.denom ∧ RealSize compileScale (d.denom / tier z 19) := by
  unfold denom
  obtain ⟨i,j,h⟩ := page_squeeze (hf := by exact fun I => plot_fun fun J r x a => Plot.app (legal_target p J) (Plot.app (legal_ieval_const d J) ‹Plot x›)) (fun i => p.target (d i))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @instSmallGPage _ qi1
   let q3 := Scale.sum fun i => p.target (ieval d i)
   let q4 := tier z 19
   let q5 := q3 / q4
   have q6 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   have q10 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 0) (Ej 5) q9) (@Iff.refl _) q6
   let q11 := Scale.v compileScale
   have q12 := Tropic.Step.cmp_link q8 q11 (Ej 5) q9 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
   let q13 := Scale.R.val q3
   let q14 := q13 / Scale.R.val q4
   let q15 := Scale.R.val (p.target (ieval d i))
   let q16 := Ej 19
   let q17 := Scale.R.val (Scale.res z.G q16)
   let q18 := q16 - q17
   let q19 := Q 510000000
   let q20 := Tropic.Step.cost q8 q19
   let q21 := Tropic.Op.mul q8 q15 q18
   let q22 := Tropic.Op.mul q8 q15 q19
   let q23 := Scale.R.val (p.target (ieval d j))
   have q24 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => Ej 5) fun h => q14)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q15) fun h =>
                                         Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 5 (fun h => q16) fun h => Tropic.Step.cost q8 q16))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Ej 50) (Tropic.fork q8 8 (fun h => q18) fun h => q20))
     (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q19) fun h => q21) (Tropic.fork q8 12 (fun h => q22) fun h => q23))) }) 0 q9 15 rfl rfl
   have q25 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => Ej 5) fun h => q14)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q15) fun h =>
                                         Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 5 (fun h => q16) fun h => Tropic.Step.cost q8 q16))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Ej 50) (Tropic.fork q8 8 (fun h => q18) fun h => q20))
     (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q19) fun h => q21) (Tropic.fork q8 12 (fun h => q22) fun h => q23))) }) 1 (Ej 5) 15 rfl rfl
   have q26 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Ej 0) q11)
   have q27 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ q24 (And.right (EjS_cmp 5)) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.rightMark _ _ _ _ q26)
   have q28 := Tropic.checked q8 ({ base := 15, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => Ej 5) fun h => q14)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q15) fun h =>
                                      Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 5 (fun h => q16) fun h => Tropic.Step.cost q8 q16))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Ej 50) (Tropic.fork q8 8 (fun h => q18) fun h => q20))
     (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q19) fun h => q21) (Tropic.fork q8 12 (fun h => q22) fun h => q23))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
   have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q25 q10 q12 _ q27 q28
   let q31 := Scale.R.val q5
   let q32 := Tropic.Step.zero q8
   let q35 := @Scale.R.val z.G 0
   have q37 := fun (q34 : Tropic.Good q8 false false q15) => @Iff.mp (q35 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 q32 q15) (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _ (@target_size z qi1 m p _)))
     (Tropic.Step.of_zero q8 q15 true q34)
   have q40 := fun (q38 : Tropic.Good q8 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q8 true true q19) (Tropic.Op.ltNot q8 q32 q19) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q19 true q38)
   have q43 := fun (q41 : ¬Tropic.Good q8 true false q15) => @Iff.mp (q35 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 q32 q15) (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _ (@target_size z qi1 m p _)))
     (Tropic.Step.sign_cover _ _ q41)
   have q46 := fun (q44 : ¬Tropic.Good q8 true false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q8 true true q19) (Tropic.Op.ltNot q8 q32 q19) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q44)
   have q47 := Tropic.Step.prod_sign _ _ _ q22 rfl _ _ (Classical.byContradiction q43) (Classical.byContradiction q46)
   let q48 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q49 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q48
   let q50 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   let q51 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q50
   let q52 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) q50
   have q53 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q50
   have q54 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q17 _ _ _ 1 q53
   have q55 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
   have q56 := Tropic.X.NF.mul q8 q17 q15 (Scale.R.val q4 * q15) q49 q51 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q52) (@Eq.refl (Hy ℝ) (Scale.R.val q4 * q15)) (Tropic.X.NF.atom q8 q17) (Tropic.X.NF.atom q8 q15) q55
   have q57 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q58 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q52)
   have q59 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q57 q58
   have q60 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (Scale.R.val q4 * q15) q13) q56 (Tropic.X.NF.atom q8 q13) q59
   have q61 := @Iff.mp (Scale.R.val (q4 * p.target (ieval d i)) ≤ q13) (Tropic.Good q8 true true (Tropic.Op.sub q8 (Scale.R.val q4 * q15) q13)) (@Tropic.Op.leSub q8 _ q13) (@Iff.mp _ _ (@RTrop.le _ _ q3) (@And.left _ _ h))
   have q62 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
   have q64 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q62 q57 q63
   have q65 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q60 q61) q64
   have q67 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q68 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q52)
   have q69 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q57 q68
   have q71 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) q50
   have q72 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q17 _ _ _ 1 q71
   have q73 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q72 rfl
   have q74 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
   have q75 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q15 _ _ _ 1 q74
   have q76 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
   have q77 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q52)
   have q78 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q76 q73 q77
   have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q81 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q79 q80
   have q82 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q16 q17) (Tropic.X.NF.atom q8 q16) (Tropic.X.NF.atom q8 q17) q81
   have q83 := Tropic.X.NF.mul _ q15 q18 q21 _ _ _ (@Eq.refl (Hy ℝ) q21) (Tropic.X.NF.atom q8 q15) q82 q78
   let q85 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Ej 0) (Ej 5)) q16) (Scale.v z.G)
   have q86 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q85)
   have q87 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q86)
   have q88 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => Ej 5) fun h => q14)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q15) fun h =>
                                         Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 5 (fun h => q16) fun h => Tropic.Step.cost q8 q16))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Ej 50) (Tropic.fork q8 8 (fun h => q18) fun h => q20))
     (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q19) fun h => q21) (Tropic.fork q8 12 (fun h => q22) fun h => q23))) }) 4 (Tropic.Step.cost q8 (Ej 5)) 15 rfl rfl
   have q89 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q88 q87) _ (@Tropic.Mag.weak q8 _ q85 _ _ _ q25 _ _ q88 (@Tropic.Step.cost_lb q8 _) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.twoMark q8 q85))
   have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q24)) _ q89
   have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q25 q10 q12 _ q90 (@Tropic.checked q8 _ _ 15 rfl rfl)
   have q92 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 19 rfl)
   have q93 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 5) q16 q9) (@Iff.refl _) q92
   let q94 := Tropic.Step.two q8
   have q95 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => Ej 5) fun h => q14)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q15) fun h =>
                                         Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 5 (fun h => q16) fun h => Tropic.Step.cost q8 q16))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Ej 50) (Tropic.fork q8 8 (fun h => q18) fun h => q20))
     (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q19) fun h => q21) (Tropic.fork q8 12 (fun h => q22) fun h => q23))) }) 5 q16 15 rfl rfl
   have q96 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => Ej 5) fun h => q14)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q15) fun h =>
                                         Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 5 (fun h => q16) fun h => Tropic.Step.cost q8 q16))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Ej 50) (Tropic.fork q8 8 (fun h => q18) fun h => q20))
     (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q19) fun h => q21) (Tropic.fork q8 12 (fun h => q22) fun h => q23))) }) 6 (Tropic.Step.cost q8 q16) 15 rfl rfl
   have q97 := Tropic.Mag.weak _ _ _ q94 _ _ q95 _ _ q96 (Tropic.Step.cost_lb q8 q16) (Tropic.Step.cmp_z _ _ _ _ q93) (Tropic.Mag.twoMark q8 q85)
   have q98 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ q85 q16 _ (@Tropic.spot_intro q8 _ 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q8 q85 _ q16 q86)) _ q97
   have q99 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q85 _ (@Tropic.Mag.ofOne q8 _ _ q24)) _ q98
   have q100 := Tropic.checked q8 ({ base := 15, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => Ej 5) fun h => q14)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q15) fun h =>
                                       Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 5 (fun h => q16) fun h => Tropic.Step.cost q8 q16))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Ej 50) (Tropic.fork q8 8 (fun h => q18) fun h => q20))
     (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q19) fun h => q21) (Tropic.fork q8 12 (fun h => q22) fun h => q23))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 5))))))) 15 rfl rfl
   have q101 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q95 q93 q12 _ q99 q100
   have q102 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 50 rfl)
   have q103 := @Iff.mp _ (¬Tropic.Cmp q8 q16 (Ej 50) q9) (@Iff.refl _) q102
   have q104 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 7 _ 15 rfl rfl) _ _ q24 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q103) (@Tropic.Mag.rightMark q8 q85 _ _ (Tropic.Mag.rootMark q8 q85))
   have q105 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => Ej 5) fun h => q14)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q15) fun h =>
                                          Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 5 (fun h => q16) fun h => Tropic.Step.cost q8 q16))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Ej 50) (Tropic.fork q8 8 (fun h => q18) fun h => q20))
     (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q19) fun h => q21) (Tropic.fork q8 12 (fun h => q22) fun h => q23))) }) 7 (Ej 50) 15 rfl rfl
   have q106 := Tropic.checked q8 ({ base := 15, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => Ej 5) fun h => q14)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q15) fun h =>
                                       Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 5 (fun h => q16) fun h => Tropic.Step.cost q8 q16))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Ej 50) (Tropic.fork q8 8 (fun h => q18) fun h => q20))
     (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q19) fun h => q21) (Tropic.fork q8 12 (fun h => q22) fun h => q23))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) 15 rfl rfl
   have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q105 q103 q12 _ q104 q106
   have q108 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q91 q101) q107
   have q111 := fun (q109 : ¬Tropic.Cmp q8 (Scale.v z.G) q16 q9) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q8 q85 _ _ q108 (@Tropic.Mag.forceOut q8 _ q85 _ q9 _ q24 q16 _ q95 q109 q12 _ q99 q100))
   have q112 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q16) (Classical.byContradiction q111)
   have q113 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v z.G) q9 q18) (@Iff.refl _) q112
   have q120 := fun (q118 : Tropic.Good q8 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q118)
   have q124 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => Ej 5) fun h => q14)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q15) fun h =>
                                          Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 5 (fun h => q16) fun h => Tropic.Step.cost q8 q16))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Ej 50) (Tropic.fork q8 8 (fun h => q18) fun h => q20))
     (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q19) fun h => q21) (Tropic.fork q8 12 (fun h => q22) fun h => q23))) }) 9 q20 15 rfl rfl
   have q127 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => Ej 5) fun h => q14)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q15) fun h =>
                                          Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 5 (fun h => q16) fun h => Tropic.Step.cost q8 q16))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Ej 50) (Tropic.fork q8 8 (fun h => q18) fun h => q20))
     (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q19) fun h => q21) (Tropic.fork q8 12 (fun h => q22) fun h => q23))) }) 10 q19 15 rfl rfl
   have q128 := @Iff.mp _ (¬Tropic.Cmp q8 q94 q19 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q129 := Tropic.checked q8 ({ base := 15, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => Ej 5) fun h => q14)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q15) fun h =>
                                       Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 5 (fun h => q16) fun h => Tropic.Step.cost q8 q16))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Ej 50) (Tropic.fork q8 8 (fun h => q18) fun h => q20))
     (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q19) fun h => q21) (Tropic.fork q8 12 (fun h => q22) fun h => q23))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 10))))))) 15 rfl rfl
   have q131 := fun (q117 : Tropic.Cmp q8 q94 q20 q9) => have q121 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 9 q20 15 rfl rfl) _ _ q24 q117 q120 (Tropic.Mag.rootMark q8 q94) :); have q122 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 _ q94 _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q24))) _ q121 :); have q123 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 9 q20 15 rfl rfl) _ q122
     (@Tropic.checked q8 _ _ 15 rfl rfl) :); have q125 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q124 q123) _ (@Tropic.Mag.weak q8 _ q94 q94 q19 _ (@Tropic.spot_intro q8 _ 10 q19 15 rfl rfl) q20 _ q124
     (@Tropic.Step.cost_lb q8 q19) q40 (Tropic.Mag.rootMark q8 q94)) :); have q126 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q94 _ (@Tropic.Mag.ofOne q8 _ _ q24)) _ q125 :);
     have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q127 q128 q12 _ q126 q129 :); (Tropic.Mag.finish _ _ q130 :)
   have q132 := Tropic.Mag.weak _ _ _ q94 _ _ q124 _ _ q127 (Tropic.Step.cost_ub _ _ q131) q120 (Tropic.Mag.twoMark q8 q85)
   have q133 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.scaleLB q8 _ q85 q19 _ (@Tropic.spot_intro q8 _ 9 q20 15 rfl rfl)) _ q132
   have q134 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q85 _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q24))) _ q133
   have q135 := Tropic.Mag.ofUnit _ _ q85 _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofMul q8 _ q15 _ (@Tropic.spot_intro q8 _ 3 q15 15 rfl rfl) q19 _ q127 q22 _ (@Tropic.spot_intro q8 _ 12 q22 15 rfl rfl) rfl
     (Tropic.Step.prod_nz q8 q15 q19 q22 rfl q37 q40)))
   have q140 := fun (q84 : Tropic.Promo q8 true q22 q21) => have q116 := (fun (q114 : Tropic.Good q8 false false q18) => Tropic.Step.cmp_link _ q94 _ _ (Tropic.Step.promo_cmp _ _ _ _ q84) (Tropic.Step.prod_nz q8 q15 q19 q22 rfl q37 q40)
     (Tropic.Step.prod_right q8 q15 q18 q21 rfl q114) :); have q136 := (Tropic.Mag.plus _ _ _ _ q135 _ (@Tropic.Mag.weak q8 _ q85 q94 q22 _ (@Tropic.spot_intro q8 _ 12 q22 15 rfl rfl) q21 _ (@Tropic.spot_intro q8 _ 11 q21 15 (@Eq.refl
     (Hy ℝ) q21) rfl) (Tropic.Step.promo_cmp _ _ _ _ q84) (Tropic.Step.prod_nz q8 q15 q19 q22 rfl q37 q40) (Tropic.Mag.twoMark q8 q85)) :); have q137 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q85 _ (@Tropic.Mag.ofMul q8 _ q15 _
     (@Tropic.spot_intro q8 _ 3 q15 15 rfl rfl) q18 _ (@Tropic.spot_intro q8 _ 8 q18 15 rfl rfl) q21 _ (@Tropic.spot_intro q8 _ 11 q21 15 (@Eq.refl (Hy ℝ) q21) rfl) (@Eq.refl (Hy ℝ) q21) (@Tropic.Step.cmp_link q8 q94 q22 q21
     (Tropic.Step.promo_cmp _ _ _ _ q84) (Tropic.Step.prod_nz q8 q15 q19 q22 rfl q37 q40)))) _ q136 :); have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 8 q18 15 rfl rfl) _ _ q24 q113 q116 _
     (Tropic.Mag.plus _ _ _ _ q134 _ q137) (@Tropic.checked q8 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q108 q138) :)
   have q141 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q142 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q143 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q141 q142 q63
   have q144 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q83 q140) q143
   have q145 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
   have q146 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q15 _ _ _ 1 q145
   have q147 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q146 rfl
   have q148 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q75 rfl
   have q149 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 0)
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
   have q150 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q147 q148 q149
   let q151 := Tropic.Op.mul q8 q15 (Tropic.Op.sub q8 (Ej 0) q16)
   have q152 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q153 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q154 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q152 q153
   have q155 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (Ej 0) q16) (Tropic.X.NF.atom q8 (Ej 0)) (Tropic.X.NF.atom q8 q16) q154
   have q156 := Tropic.X.NF.mul _ q15 _ q151 _ _ _ (@Eq.refl (Hy ℝ) q151) (Tropic.X.NF.atom q8 q15) q155 q150
   have q157 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Ej 0) q16)) (Tropic.Op.leSub q8 (Ej 0) q16) (@And.left _ _ (@Ej_trigger _))
   have q158 := Tropic.Step.prod_sign _ _ _ q151 (@Eq.refl (Hy ℝ) q151) _ _ (Classical.byContradiction q43) q157
   have q159 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q160 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q161 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q159 q160 q63
   have q162 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 true _ _ q156 q158) q161
   let q163 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q164 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q163
   have q165 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q15 _ _ _ 1 q164
   have q166 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q165 rfl
   have q167 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) q163)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
   have q168 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q166 q147 q167
   let q169 := Tropic.Op.sub q8 (Ej 0) q19
   let q170 := Tropic.Op.mul q8 q15 q169
   have q171 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q163 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q172 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q173 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q171 q172
   have q174 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (Ej 0) q19) (Tropic.X.NF.atom q8 (Ej 0)) (Tropic.X.NF.atom q8 q19) q173
   have q175 := Tropic.X.NF.mul _ q15 _ q170 _ _ _ (@Eq.refl (Hy ℝ) q170) (Tropic.X.NF.atom q8 q15) q174 q168
   have q176 := @Iff.mp _ (Tropic.Good q8 false false q169) (Tropic.Op.eqSub q8 (Ej 0) q19) (And.left (And.right (Ej_trigger 0)))
   have q177 := Tropic.Step.of_zero _ _ false (Tropic.Step.prod_right _ q15 _ q170 rfl q176)
   have q178 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q179 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) q163))
   have q180 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q178 q179
   have q181 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) q163))
   have q182 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q180 q181
   have q183 := Tropic.X.D.plus _ _ _ _ _ _ q162 (Tropic.X.D.good _ _ q22 _ _ _ q175 q177) q182
   have q184 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q159 q58
   have q185 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q52) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15
     (nat_lit 1) q163))
   have q186 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q184 q185
   have q187 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) q163))
   have q188 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q141 q187
   have q190 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
   have q191 := Tropic.X.NF.mul q8 q15 q19 q22 q51 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q163) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15
     (nat_lit 1) q163)) (@Eq.refl (Hy ℝ) q22) (Tropic.X.NF.atom q8 q15) (Tropic.X.NF.atom q8 q19) q190
   have q192 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q15 (nat_lit 1) q163) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q195 := fun (q33 : Tropic.Good q8 true true q13) => have q66 := (Tropic.X.D.good _ _ q22 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q8)))) (Tropic.X.NF.atom q8 q13) q33 :); have q70 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q66 q67) q65 q69 :); have q189 := (Tropic.X.D.plus _ _ _ _ _ _ q70
     (Tropic.X.D.plus _ _ _ _ _ _ q144 q183 q186) q188 :); have q193 := (Tropic.Step.sign_zero _ _ q47 (Tropic.X.D.doneNeg _ _ _ _ _ q189 q191 q192) :); (Tropic.Step.prod_nz q8 q15 q19 q22 (@Eq.refl (Hy ℝ) q22) q37 q40 q193 :)
   have q196 := @Iff.mpr (q35 < q13) (¬Tropic.Good q8 true true q13) (Tropic.Op.ltNot q8 q32 q13) q195
   have q203 := fun (q198 : Tropic.Good q8 false false q13) => have q199 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q8 _ q22 _ _ (@Tropic.X.D.good q8 _ q22 _ q13 _ (Tropic.X.NF.atom q8 q13)
     (@Tropic.Step.of_zero q8 q13 _ q198)) q67) q65 q69 :); have q200 := (Tropic.X.D.plus _ _ _ _ _ _ q199 (Tropic.X.D.plus _ _ _ _ _ _ q144 q183 q186) q188 :); have q201 := (Tropic.Step.sign_zero _ _ q47
     (Tropic.X.D.doneNeg _ _ _ _ _ q200 q191 q192) :); (Tropic.Step.prod_nz q8 q15 q19 q22 (@Eq.refl (Hy ℝ) q22) q37 q40 q201 :)
   let q205 := Tropic.Op.inv q8 q17
   have q209 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q85 _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q24))) _ (@Tropic.Mag.scaleLB q8 _ q85 q19 _ q124)
   have q213 := fun (q207 : Tropic.Promo q8 true q19 q18) => have q208 := (Tropic.Step.cmp_link _ q94 _ _ (Tropic.Step.promo_cmp _ _ _ _ q207) q40 :); have q210 := (Tropic.Mag.plus _ _ _ _ q209 _ (@Tropic.Mag.plus q8 _ q85 _ q132 _
     (@Tropic.Mag.weak q8 _ q85 q94 q19 _ q127 q18 _ (@Tropic.spot_intro q8 _ 8 q18 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q207) q40 (Tropic.Mag.twoMark q8 q85))) :); have q211 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q8 _ 8 q18 15 rfl rfl) _ _ q24 q113 q208 _ q210 (@Tropic.checked q8 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q108 q211) :)
   have q214 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q215 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q214 q79 q63
   have q216 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q82 q213) q215
   have q218 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q219 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q220 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q79 q219
   have q222 := Tropic.X.D.good _ _ q19 _ _ _ q174 (Tropic.Step.of_zero _ _ false q176)
   have q223 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q224 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q223 q152 q63
   have q225 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q155 q157) q224
   have q226 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q163)
   have q227 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q223 q226
   have q228 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q163) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q229 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q227 q228
   have q230 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q152 q226
   have q234 := fun (q206 : ¬Tropic.Promo q8 true q19 q17) => have q217 := (Tropic.X.D.lack q8 q19 true q17 q49 (Tropic.X.NF.atom q8 q17) q206 :); have q221 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q217 q218) q216 q220 :); have q231 := (Tropic.X.D.plus _ _ _ _ _ _ q221 (Tropic.X.D.plus _ _ _ _ _ _ q222 q225 q229) q230 :); have q232 := (Tropic.X.D.doneNeg _ _ _ _ _ q231
     (Tropic.X.NF.atom q8 q19) q171 :); (@Iff.mp (0 < q19) (¬Tropic.Good q8 true true q19) (Tropic.Op.ltNot q8 q32 q19) (@And.left _ _ (@Q_large _)) q232 :)
   have q235 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q234)
   have q237 := fun (q204 : Tropic.Good q8 false false q205) => Tropic.Step.cmp_link _ q94 _ _ q235 q40 (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q17 q205 rfl _ _) q204)
   have q244 := fun (q238 : ¬Tropic.Good q8 true false q13) => have q239 := (Tropic.X.D.good q8 true q22 true q13 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (Tropic.X.NF.atom q8 q13) (Tropic.Step.sign_cover _ _ q238) :); have q240 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q239 q67) q65 q69 :);
     have q241 := (Tropic.X.D.plus _ _ _ _ _ _ q240 (Tropic.X.D.plus _ _ _ _ _ _ q144 q183 q186) q188 :); have q242 := (Tropic.Step.sign_zero _ _ q47 (Tropic.X.D.doneNeg _ _ _ _ _ q241 q191 q192) :);
     (Tropic.Step.prod_nz q8 q15 q19 q22 (@Eq.refl (Hy ℝ) q22) q37 q40 q242 :)
   have q247 := fun (q245 : ¬Tropic.Good q8 true false q205) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q234) (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q17 q205 rfl _ _) (@Tropic.Step.sign_cover q8 q205 q245))
   have q248 := Tropic.Step.prod_sign q8 q13 q205 q14 (Tropic.Op.divRow q8 q13 q17) false false (Classical.byContradiction q244) (Classical.byContradiction q247)
   have q250 := fun (q197 : Tropic.Good q8 true true q14) => Tropic.Step.prod_nz q8 q13 q205 q14 (Tropic.Op.divRow q8 q13 q17) q203 q237 (Tropic.Step.sign_zero _ _ q248 q197)
   have q251 := @Iff.mpr (q35 < q31) (¬Tropic.Good q8 true true q14) (Tropic.Op.ltNot q8 q32 q14) q250
   have q255 := fun (q253 : Tropic.Good q8 false false q23) => @Iff.mp (q35 < q23) (¬Tropic.Good q8 true true q23) (Tropic.Op.ltNot q8 q32 q23) (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _ (@target_size z qi1 m p _)))
     (Tropic.Step.of_zero q8 q23 true q253)
   have q256 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 13 q23 15 rfl rfl) _ _ q24 (@And.left _ _ (@And.right _ _ (@target_size z qi1 m p _))) q255 (Tropic.Mag.rightMark _ _ _ _ q26)
   let q258 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q259 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q258
   have q260 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q17 _ _ _ 1 q259
   have q261 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q260 rfl
   have q262 := Tropic.X.NF.mul q8 q17 q23 (Scale.R.val q4 * q23) q49 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q258) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q8) q17 (nat_lit 1) q258)) (@Eq.refl (Hy ℝ) (Scale.R.val q4 * q23)) (Tropic.X.NF.atom q8 q17) (Tropic.X.NF.atom q8 q23) q261
   have q263 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) q258) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q264 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q265 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q263 q264
   have q266 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q13 (Scale.R.val q4 * q23)) (Tropic.X.NF.atom q8 q13) q262 q265
   have q267 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q205 _ _ _ 1 q259
   have q268 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q17 _ _ _ 1 q267
   have q269 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q268 (@Eq.refl Bool true)
   have q270 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
   have q271 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q13 _ _ _ 1 q270
   have q272 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q271 (@Eq.refl Bool true)
   have q273 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205
     (nat_lit 1) q258))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8)))))
   have q274 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q269 q272 q273
   have q275 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl (Tropic.X.NF.atom q8 q205) q266 q274
   have q276 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q8 q205 (Tropic.Op.sub q8 q13 (Scale.R.val q4 * q23)))
   have q277 := @Iff.mp (q13 ≤ Scale.R.val (q4 * p.target (ieval d j))) (Tropic.Good q8 true true (Tropic.Op.sub q8 q13 (Scale.R.val q4 * q23))) (@Tropic.Op.leSub q8 q13 _) (@Iff.mp _ _ (@RTrop.le _ q3 _) (@And.right _ _ h))
   have q278 := Tropic.Step.prod_sign _ _ _ _ q276 _ _ (Classical.byContradiction q247) q277
   have q279 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q280 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205 (nat_lit 1) q258)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q281 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q279 q280 q63
   have q282 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 true _ _ q275 q278) q281
   have q283 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
   have q284 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q17 _ _ _ 1 q283
   have q285 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q284 (@Eq.refl Bool true)
   have q286 := Tropic.X.NF.mul _ q17 _ (Tropic.Op.mul q8 q17 q205) _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q8 q17 q205)) (Tropic.X.NF.atom q8 q17) (Tropic.X.NF.atom q8 q205) q285
   have q287 := Tropic.Op.subRow q8 (Tropic.Op.mul q8 q17 q205) q9
   have q288 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q289 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
   have q290 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q288 q289
   have q291 := Tropic.X.NF.sub _ _ _ _ _ _ _ q287 q286 (Tropic.X.NF.one q8) q290
   have q292 := @Eq.refl (Hy ℝ) (@Tropic.Op.mul q8 (Tropic.Op.sub q8 (Tropic.Op.mul q8 q17 q205) q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q258))
   have q293 := @Eq.refl (Hy ℝ) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q258)
   have q294 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q259 rfl
   have q295 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q17 _ _ _ 1 q267
   have q296 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q295 (@Eq.refl Bool true)
   have q297 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q258) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205 (nat_lit 1) q258)))
   have q298 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q294 q296 q297
   have q299 := Tropic.X.NF.mul _ _ _ _ _ _ _ q292 q291 q293 q298
   have q300 := Tropic.Step.of_zero _ (@Tropic.Op.mul q8 (Tropic.Op.sub q8 (Tropic.Op.mul q8 q17 q205) q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q258)) true (@Tropic.X.clearEq q8 q17 q205 _ rfl
     (@Tropic.Step.cmp_link q8 q94 q19 q17 q235 q40))
   have q301 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q258 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q302 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205 (nat_lit 1) q258)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q303 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q301 q302 q63
   have q304 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q299 q300) q303
   have q305 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q258)
   have q306 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q258))
   have q307 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q305 q302 q306
   have q308 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q258 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q310 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
   have q311 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q301 q310
   have q313 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q13 _ _ _ 1 q283
   have q314 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q313 (@Eq.refl Bool true)
   have q315 := Tropic.X.NF.mul _ q13 _ q14 _ _ _ (Tropic.Op.divRow q8 q13 q17) (Tropic.X.NF.atom q8 q13) (Tropic.X.NF.atom q8 q205) q314
   have q316 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q319 := fun (q257 : ¬Tropic.Cmp q8 q94 q14 q23) => have q309 := (Tropic.X.D.small q8 true q14 true q23 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q258) (Tropic.X.NF.atom q8 q23) q257 :);
     have q312 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q309 q308) (Tropic.X.D.plus _ _ _ _ _ _ q282 q304 q307) q311 :); have q317 := (Tropic.Step.sign_zero _ _ q248 (Tropic.X.D.doneNeg _ _ _ _ _ q312 q315 q316) :);
     (Tropic.Step.prod_nz q8 q13 q205 q14 (Tropic.Op.divRow q8 q13 q17) q203 q237 q317 :)
   have q320 := Tropic.Step.prod_nz q8 q13 q205 q14 (Tropic.Op.divRow q8 q13 q17) q203 q237
   have q321 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => Ej 5) fun h => q14)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q15) fun h =>
                                          Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 5 (fun h => q16) fun h => Tropic.Step.cost q8 q16))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Ej 50) (Tropic.fork q8 8 (fun h => q18) fun h => q20))
     (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q19) fun h => q21) (Tropic.fork q8 12 (fun h => q22) fun h => q23))) }) 2 q14 15 rfl rfl
   have q322 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => Ej 5) fun h => q14)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q15) fun h =>
                                          Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 5 (fun h => q16) fun h => Tropic.Step.cost q8 q16))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Ej 50) (Tropic.fork q8 8 (fun h => q18) fun h => q20))
     (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q19) fun h => q21) (Tropic.fork q8 12 (fun h => q22) fun h => q23))) }) 13 q23 15 rfl rfl
   have q323 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Ej 0) q11)
   have q324 := Tropic.Mag.weak _ _ _ _ _ _ q321 _ _ q322 (Classical.byContradiction q319) q320 q323
   have q327 := fun (q252 : ¬Tropic.Cmp q8 q11 q14 q9) => have q325 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (@Tropic.spot_intro q8 _ 2 q14 15 rfl rfl) q252 q12 _ (Tropic.Mag.plus _ _ _ _ q256 _ q324) (@Tropic.checked q8 _ _ 15 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q325) :)
   have q336 := fun (q334 : ¬Tropic.Cmp q8 q11 q9 q15) => @Iff.mp _ (¬¬Grow q11 1 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@target_size z qi1 m p _))) (@Iff.mpr _ _ (@Iff.refl _) q334)
   have q337 := Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (@Tropic.spot_intro q8 _ 3 q15 15 rfl rfl) (Classical.byContradiction q336) q12 (Tropic.Mag.rightMark _ _ _ _ q26)
   have q339 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q205 _ _ _ 1 q53
   have q340 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q17 _ _ _ 1 q339
   have q341 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q340 (@Eq.refl Bool true)
   have q342 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q271 rfl
   have q343 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205
     (nat_lit 1) q50))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8)))))
   have q344 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q341 q342 q343
   have q345 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl (Tropic.X.NF.atom q8 q205) q60 q344
   have q346 := Tropic.X.D.good _ _ q15 true _ _ q345 (@Tropic.Step.prod_sign q8 q205 _ _ rfl _ _ (Classical.byContradiction q247) q61)
   have q347 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205 (nat_lit 1) q50)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q348 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q316 q347 q63
   have q349 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q8 (Tropic.Op.sub q8 (Tropic.Op.mul q8 q17 q205) q9) q51)
   have q350 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q53 rfl
   have q351 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q17 _ _ _ 1 q339
   have q352 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q351 (@Eq.refl Bool true)
   have q353 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q50) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17
     (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205 (nat_lit 1) q50)))
   have q354 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q350 q352 q353
   have q355 := Tropic.X.NF.mul _ _ _ _ _ _ _ q349 q291 (@Eq.refl (Hy ℝ) q51) q354
   have q356 := Tropic.X.clearEq q8 q17 q205 q51 rfl (Tropic.Step.cmp_link _ q94 _ _ q235 q40)
   have q357 := Tropic.Step.of_zero _ (Tropic.Op.mul q8 (Tropic.Op.sub q8 (Tropic.Op.mul q8 q17 q205) q9) q51) false q356
   have q358 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q50)
   have q359 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q17 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205 (nat_lit 1) q50)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q360 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q50) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))))
   have q361 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q358 q359 q360
   have q362 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q346 q348) (Tropic.X.D.good _ _ q15 _ _ _ q355 q357) q361
   have q364 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q50)
   have q365 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q316 q364
   have q367 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q370 := fun (q338 : ¬Tropic.Cmp q8 q94 q15 q14) => have q363 := (Tropic.X.D.small q8 true q15 true q14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q205 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) q315 q338 :); have q366 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q363 q279) q362 q365 :);
     have q368 := (Tropic.X.D.doneNeg _ _ _ _ _ q366 (Tropic.X.NF.atom q8 q15) q367 :);
     (@Iff.mp (q35 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 q32 q15) (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _ (@target_size z qi1 m p _))) q368 :)
   have q371 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 3 q15 15 rfl rfl) _ _ q321 (Classical.byContradiction q370) q37 q323
   have q374 := fun (q1 : ¬(0 < q3 ∧ RealSize compileScale q5)) => have q332 := (fun (q30 : ¬¬Grow q11 1 q31) => have q328 := (@Iff.mpr _ (¬¬Grow q11 1 q31) (Iff.refl (¬Scale.Tiny compileScale q31)) q30 :); have q329 := (@And.intro
     (Scale.Mod compileScale q31) _ (Classical.byContradiction q327) q328 :); have q330 := (And.intro (Iff.mpr (@RTrop.lt z.G 0 q5) q251) q329 :); have q331 := (@And.intro _ (RealSize compileScale q5) (Iff.mpr
     (@RTrop.lt z.G 0 q3) q196) q330 :); (q1 q331 :) :); have q333 := (@Iff.mp _ (¬Tropic.Cmp q8 q11 q9 q14) (@Iff.refl _) (Classical.byContradiction q332) :); have q372 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q8 _ 2 q14 15 rfl rfl) _ _ q24 q333 q320 _ (Tropic.Mag.plus _ _ _ _ q337 _ q371) (@Tropic.checked q8 _ _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q372) :)
   exact Classical.byContradiction q374)
end Menu


namespace Menu
variable (d : Menu p)

theorem denom_pos : 0 < d.denom := d.denom_size.1

theorem rate_size : payScale.Mod (d.rate / d.denom).val := by
  unfold rate
  obtain ⟨i,j,h⟩ := page_squeeze (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Job.legal_rate p J) (Plot.app (legal_ieval_const d J) ‹Plot x›)) (fun i => p.rate (d i))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @instSmallGPage _ qi1
   have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 5) q6) (@Iff.refl _) q3
   have q8 := Tropic.Step.cmp_link q5 (Scale.v compileScale) (Ej 5) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
   let q9 := Tropic.Step.cost q5 (Scale.v compileScale)
   let q10 := Scale.R.val (Scale.sum fun i => p.rate (ieval d i))
   let q11 := Scale.R.val (denom d)
   let q12 := q10 / q11
   let q13 := Tropic.Op.inv q5 q11
   let q14 := Scale.R.val (Scale.res z.G (Ej 19))
   let q15 := Scale.R.val (p.rate (ieval d j))
   let q16 := tier z 19
   let q17 := Scale.R.val q16 * q15
   let q18 := Tropic.Op.inv q5 q14
   let q19 := q11 / Scale.R.val q16
   let q20 := Scale.R.val (p.rate (ieval d i))
   let q21 := Scale.R.val q16 * q20
   let q22 := Tropic.Op.sub q5 q21 q10
   have q23 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 14) (Tropic.fork q5 6 (fun h => q12) (Tropic.fork q5 7 (fun h => q11) fun h => q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => q10) fun h => q14) (Tropic.fork q5 11 (fun h => q15) fun h => q17)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q18) fun h => q19) (Tropic.fork q5 15 (fun h => q22) (Tropic.fork q5 16 (fun h => q20)
     fun h => q21)))) }) 4 (Tropic.Step.cost q5 (Ej 5)) 25 rfl rfl
   let q24 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 5)) (Scale.v payScale)
   have q25 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q24)
   have q26 := Tropic.Mag.marked _ _ _ _ _ q23 (Tropic.Mag.rightMark _ _ _ _ q25)
   have q27 := Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q5 _ q24 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 25 rfl rfl) _ _ q23 (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.twoMark q5 q24))
   have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q6 25 rfl rfl))) _ q27
   have q29 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 14) (Tropic.fork q5 6 (fun h => q12) (Tropic.fork q5 7 (fun h => q11) fun h => q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => q10) fun h => q14) (Tropic.fork q5 11 (fun h => q15) fun h => q17)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q18) fun h => q19) (Tropic.fork q5 15 (fun h => q22) (Tropic.fork q5 16 (fun h => q20)
     fun h => q21)))) }) 1 q6 25 rfl rfl
   have q30 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 14) (Tropic.fork q5 6 (fun h => q12) (Tropic.fork q5 7 (fun h => q11) fun h => q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => q10) fun h => q14) (Tropic.fork q5 11 (fun h => q15) fun h => q17)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q18) fun h => q19) (Tropic.fork q5 15 (fun h => q22) (Tropic.fork q5 16 (fun h => q20)
     fun h => q21)))) }) 3 (Ej 5) 25 rfl rfl
   have q31 := Tropic.checked q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 5
                                      (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 14) (Tropic.fork q5 6 (fun h => q12) (Tropic.fork q5 7 (fun h => q11) fun h => q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => q10) fun h => q14) (Tropic.fork q5 11 (fun h => q15) fun h => q17)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q18) fun h => q19) (Tropic.fork q5 15 (fun h => q22) (Tropic.fork q5 16 (fun h => q20)
     fun h => q21)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
   have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q30 q7 q8 _ q28 q31
   have q33 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 14 rfl)
   have q34 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 5) (Ej 14) q6) (@Iff.refl _) q33
   have q35 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 25 rfl rfl) _ _ q29 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q34) (@Tropic.Mag.rightMark q5 q24 _ _ (Tropic.Mag.rootMark q5 q24))
   have q36 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 14) (Tropic.fork q5 6 (fun h => q12) (Tropic.fork q5 7 (fun h => q11) fun h => q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => q10) fun h => q14) (Tropic.fork q5 11 (fun h => q15) fun h => q17)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q18) fun h => q19) (Tropic.fork q5 15 (fun h => q22) (Tropic.fork q5 16 (fun h => q20)
     fun h => q21)))) }) 5 (Ej 14) 25 rfl rfl
   have q37 := Tropic.checked q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 5
                                      (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 14) (Tropic.fork q5 6 (fun h => q12) (Tropic.fork q5 7 (fun h => q11) fun h => q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => q10) fun h => q14) (Tropic.fork q5 11 (fun h => q15) fun h => q17)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q18) fun h => q19) (Tropic.fork q5 15 (fun h => q22) (Tropic.fork q5 16 (fun h => q20)
     fun h => q21)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 5))))) 25 rfl rfl
   have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q36 q34 q8 _ q35 q37
   have q40 := Iff.mp (@RTrop.lt z.G 0 (denom d)) (@And.left _ _ (@denom_size z qi1 m p d))
   have q44 := fun (q39 : Tropic.Good q5 false false q11) => have q41 := (Iff.mpr (Tropic.Step.inv_good q5 q11 q13 rfl false false) q39 :); have q42 := (Iff.mp (Tropic.Step.inv_good q5 q11 q13 rfl true true)
     (Tropic.Step.of_zero _ _ true q41) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q11) q40 q42 :)
   have q45 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 14) (Tropic.fork q5 6 (fun h => q12) (Tropic.fork q5 7 (fun h => q11) fun h => q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => q10) fun h => q14) (Tropic.fork q5 11 (fun h => q15) fun h => q17)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q18) fun h => q19) (Tropic.fork q5 15 (fun h => q22) (Tropic.fork q5 16 (fun h => q20)
     fun h => q21)))) }) 7 q11 25 rfl rfl
   have q46 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 14) (Tropic.fork q5 6 (fun h => q12) (Tropic.fork q5 7 (fun h => q11) fun h => q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => q10) fun h => q14) (Tropic.fork q5 11 (fun h => q15) fun h => q17)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q18) fun h => q19) (Tropic.fork q5 15 (fun h => q22) (Tropic.fork q5 16 (fun h => q20)
     fun h => q21)))) }) 8 q13 25 rfl rfl
   have q47 := Tropic.Mag.ofInv _ _ _ _ q45 _ _ q46 (@Eq.refl (Hy ℝ) q13) q44
   have q48 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q47)
   have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q24 _ (@Tropic.Mag.ofOne q5 _ _ q29)) _ q48
   let q52 := Tropic.Step.two q5
   let q53 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   let q54 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q55 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) q54)
   have q56 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q54
   have q57 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q14 _ _ _ 1 q56
   have q58 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
   have q59 := Tropic.X.NF.mul q5 q14 q20 q21 q53 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q54) q55 (@Eq.refl (Hy ℝ) q21) (Tropic.X.NF.atom q5 q14) (Tropic.X.NF.atom q5 q20) q58
   have q65 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 14) (Tropic.fork q5 6 (fun h => q12) (Tropic.fork q5 7 (fun h => q11) fun h => q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => q10) fun h => q14) (Tropic.fork q5 11 (fun h => q15) fun h => q17)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q18) fun h => q19) (Tropic.fork q5 15 (fun h => q22) (Tropic.fork q5 16 (fun h => q20)
     fun h => q21)))) }) 10 q14 25 rfl rfl
   have q66 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 14) (Tropic.fork q5 6 (fun h => q12) (Tropic.fork q5 7 (fun h => q11) fun h => q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => q10) fun h => q14) (Tropic.fork q5 11 (fun h => q15) fun h => q17)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q18) fun h => q19) (Tropic.fork q5 15 (fun h => q22) (Tropic.fork q5 16 (fun h => q20)
     fun h => q21)))) }) 16 q20 25 rfl rfl
   have q67 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 5
                                         (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 14) (Tropic.fork q5 6 (fun h => q12) (Tropic.fork q5 7 (fun h => q11) fun h => q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => q10) fun h => q14) (Tropic.fork q5 11 (fun h => q15) fun h => q17)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q18) fun h => q19) (Tropic.fork q5 15 (fun h => q22) (Tropic.fork q5 16 (fun h => q20)
     fun h => q21)))) }) 17 q21 25 rfl rfl
   have q71 := Iff.mp (@RTrop.lt z.G 0 (denom d / q16)) (@And.left _ _ (@And.right _ _ (@denom_size z qi1 m p d)))
   have q74 := fun (q72 : ¬Tropic.Good q5 true false q13) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q11) q40 (@Iff.mp _ _
     (Tropic.Step.inv_good q5 q11 q13 rfl true true) (@Tropic.Step.sign_cover q5 q13 q72))
   have q75 := Iff.mp (Tropic.Step.inv_good q5 q11 q13 rfl true false) (Classical.byContradiction q74)
   let q77 := Scale.R.val (denom d / q16)
   have q79 := fun (q70 : Tropic.Good q5 false false q14) => have q76 := (Tropic.Step.prod_sign q5 q11 q18 q19 (Tropic.Op.divRow q5 q11 q14) false true q75 (@Iff.mpr _ _ (@Tropic.Step.inv_good q5 q14 q18 rfl _ _)
     (@Tropic.Step.of_zero q5 q14 _ q70)) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q77) (¬Tropic.Good q5 true true q19) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q19) q71 q76 :)
   have q80 := Tropic.Mag.ofInv _ _ _ _ q65 _ _ (@Tropic.spot_intro q5 _ 13 q18 25 rfl rfl) rfl q79
   have q81 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q80)
   have q87 := fun (q82 : Tropic.Good q5 false false q18) => have q83 := (Tropic.Step.of_zero q5 q14 true (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q14 q18 rfl _ _) q82) :); have q84 := (Iff.mpr
     (Tropic.Step.inv_good q5 q14 q18 rfl true true) q83 :); have q85 := (Tropic.Step.prod_sign q5 q11 q18 q19 (Tropic.Op.divRow q5 q11 q14) false true q75 q84 :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q77) (¬Tropic.Good q5 true true q19) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q19) q71 q85 :)
   have q88 := Tropic.Step.prod_nz q5 q11 q18 q19 (Tropic.Op.divRow q5 q11 q14) q44 q87
   have q89 := Tropic.Mag.ofMul _ _ _ _ q45 _ _ (@Tropic.spot_intro q5 _ 13 q18 25 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 14 q19 25 rfl rfl) (Tropic.Op.divRow q5 q11 q14) q88
   have q90 := Tropic.Mag.plus _ _ _ _ q81 _ (Tropic.Mag.ofUnit _ _ q24 _ q89)
   have q92 := And.right (@And.right _ _ (@And.right _ _ (@denom_size z qi1 m p d)))
   have q94 := fun (q91 : ¬Tropic.Cmp q5 (Scale.v compileScale) q6 q19) => @Iff.mp _ (¬¬Grow (Scale.v compileScale) 1 q77) (@Iff.refl _) q92 (@Iff.mpr _ _ (@Iff.refl _) q91)
   have q98 := fun (q96 : Tropic.Good q5 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q96)
   have q104 := fun (q95 : Tropic.Cmp q5 q52 q9 q6) => have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q9 25 rfl rfl) _ _ q29 q95 q98 (Tropic.Mag.twoMark q5 (Ej 0)) :); have q100 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q29))) _ q99 :); have q101 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q9 25 rfl rfl) _ q100 (@Tropic.checked q5 _ _ 25 rfl rfl) :);
     have q102 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ q29 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7) q101 :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q30 q7 q8 _ q102 (@Tropic.checked q5 _ _ 25 rfl rfl) :);
     (Tropic.Mag.finish _ _ q103 :)
   have q105 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 5
                                          (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 14) (Tropic.fork q5 6 (fun h => q12) (Tropic.fork q5 7 (fun h => q11) fun h => q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => q10) fun h => q14) (Tropic.fork q5 11 (fun h => q15) fun h => q17)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q18) fun h => q19) (Tropic.fork q5 15 (fun h => q22) (Tropic.fork q5 16 (fun h => q20)
     fun h => q21)))) }) 0 q9 25 rfl rfl
   have q106 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 5
                                          (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 14) (Tropic.fork q5 6 (fun h => q12) (Tropic.fork q5 7 (fun h => q11) fun h => q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => q10) fun h => q14) (Tropic.fork q5 11 (fun h => q15) fun h => q17)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q18) fun h => q19) (Tropic.fork q5 15 (fun h => q22) (Tropic.fork q5 16 (fun h => q20)
     fun h => q21)))) }) 2 (Scale.v compileScale) 25 rfl rfl
   have q107 := Tropic.Mag.weak _ _ _ q52 _ _ q105 _ _ q106 (Tropic.Step.cost_ub _ _ q104) q98 (Tropic.Mag.twoMark q5 q24)
   have q108 := Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.weak q5 _ q24 _ _ _ q106 q6 _ q29 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q5 q52 q9 _ (Tropic.Step.cost_ub _ _ q104) q98) (Tropic.Mag.rightMark _ _ _ _ q25))
   have q109 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q24 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q29))) _ q108
   have q110 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q9 25 rfl rfl) _ q109 (@Tropic.checked q5 _ _ 25 rfl rfl)
   have q111 := Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q5 _ 14 q19 25 rfl rfl) (Classical.byContradiction q94) q8 q110
   have q123 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q55
   have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q125 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q124 q123
   have q126 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q21 q10) q59 (Tropic.X.NF.atom q5 q10) q125
   have q127 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
   have q128 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) q54) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q129 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q128 q124 q127
   have q131 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q132 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q128 q131
   let q151 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q152 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) q151)
   have q153 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q151
   have q154 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q14 _ _ _ 1 q153
   have q155 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q154 rfl
   have q156 := Tropic.X.NF.mul q5 q14 q15 q17 q53 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q151) q152 (@Eq.refl (Hy ℝ) q17) (Tropic.X.NF.atom q5 q14) (Tropic.X.NF.atom q5 q15) q155
   have q157 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) q151) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q159 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) q151) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q160 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q161 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q159 q160
   have q162 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q10 q17) (Tropic.X.NF.atom q5 q10) q156 q161
   have q163 := @Iff.mp (q10 ≤ Scale.R.val (q16 * p.rate (ieval d j))) (Tropic.Good q5 true true (Tropic.Op.sub q5 q10 q17)) (Tropic.Op.leSub q5 q10 q17) (@Iff.mp _ _ (@RTrop.le _ _ _) (@And.right _ _ h))
   have q164 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q165 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q164 q159 q127
   have q166 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q162 q163) q165
   have q167 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q168 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q159 q167
   have q169 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q55 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q174 := fun (q171 : ¬Tropic.Good q5 true false q14) => have q172 := (Tropic.Step.prod_sign q5 q11 q18 q19 (Tropic.Op.divRow q5 q11 q14) false true q75 (@Iff.mpr _ _ (Tropic.Step.inv_good q5 q14 q18 rfl true true)
     (@Tropic.Step.sign_cover q5 q14 q171)) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q77) (¬Tropic.Good q5 true true q19) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q19) q71 q172 :)
   have q175 := Iff.mpr (Tropic.Step.inv_good q5 q14 q18 rfl true false) (Classical.byContradiction q174)
   have q177 := @Iff.mp (Scale.R.val (q16 * p.rate (ieval d i)) ≤ q10) (Tropic.Good q5 true true q22) (Tropic.Op.leSub q5 q21 q10) (@Iff.mp _ _ (@RTrop.le _ _ _) (@And.left _ _ h))
   have q178 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q5 q22 q18)) _ _ q177 q175
   have q182 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 5
                                          (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 14) (Tropic.fork q5 6 (fun h => q12) (Tropic.fork q5 7 (fun h => q11) fun h => q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => q10) fun h => q14) (Tropic.fork q5 11 (fun h => q15) fun h => q17)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q18) fun h => q19) (Tropic.fork q5 15 (fun h => q22) (Tropic.fork q5 16 (fun h => q20)
     fun h => q21)))) }) 11 q15 25 rfl rfl
   have q183 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 5
                                          (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 5)) fun h => Ej 14) (Tropic.fork q5 6 (fun h => q12) (Tropic.fork q5 7 (fun h => q11) fun h => q13)))) (Tropic.fork q5 12 (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => q10) fun h => q14) (Tropic.fork q5 11 (fun h => q15) fun h => q17)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q18) fun h => q19) (Tropic.fork q5 15 (fun h => q22) (Tropic.fork q5 16 (fun h => q20)
     fun h => q21)))) }) 12 q17 25 rfl rfl
   have q196 := fun (q1 : ¬Scale.Mod payScale (Scale.R.val ((Scale.sum fun i => p.rate (ieval d i)) / denom d))) => have q64 := (fun (q61 : Tropic.Good q5 false false q10) => have q62 := (Tropic.Step.prod_left q5 q10 q13 q12
     (Tropic.Op.divRow q5 q10 q11) q61 :); (Tropic.Step.cmp_z q5 (Scale.v payScale) q12 q6 q1 q62 :) :); have q121 := (fun (q60 : Tropic.Cmp q5 q52 q10 q21) => have q68 := (Tropic.Mag.ofMul _ _ _ _ q65 _ _ q66 _ _ q67 (@Eq.refl (Hy ℝ) q21)
     (Tropic.Step.cmp_link _ _ _ _ q60 q64) :); have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q24 _ (@Tropic.Mag.ofMul q5 _ q10 _ (@Tropic.spot_intro q5 _ 9 q10 25 rfl rfl) q13 _ q46 q12 _
     (@Tropic.spot_intro q5 _ 6 q12 25 rfl rfl) (Tropic.Op.divRow q5 q10 q11) (@Tropic.Step.cmp_z q5 _ q12 q6 q1))) _ (Tropic.Mag.ofUnit _ _ q24 _ q68) :); have q114 := (fun (q112 : Tropic.Good q5 false false q20) =>
     Tropic.Step.cmp_link _ _ _ _ q60 q64 (Tropic.Step.prod_right q5 q14 q20 q21 rfl q112) :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _ q66 _ _ q29 (@Job.rate_size _ qi1 m p (ieval d i)) q114 (@Tropic.Mag.rightMark q5 q24 _ _
     (Tropic.Mag.rootMark q5 q24)) :); have q116 := (Tropic.Mag.plus _ _ _ _ q115 _ (@Tropic.Mag.weak q5 _ q24 q52 q10 _ (@Tropic.spot_intro q5 _ 9 q10 25 rfl rfl) q21 _ q67 q60 q64 (Tropic.Mag.twoMark q5 q24)) :);
     have q117 := (Tropic.Mag.plus _ _ _ _ q90 _ (Tropic.Mag.plus _ _ _ _ q111 _ q116) :); have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q69) _ q117 :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _
     (@Tropic.spot_intro q5 _ 6 q12 25 rfl rfl) q1 q8 _ q118 (@Tropic.checked q5 _ _ 25 rfl rfl) :); have q120 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q38) q119 :); (Tropic.Mag.finish _ _ q120 :) :);
     have q122 := (Tropic.X.D.small q5 false q10 false q21 q55 q59 q121 :); have q136 := (fun (q51 : ¬Tropic.Cmp q5 q52 q10 q22) => have q130 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q126 q51) q129 :);
     have q133 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q122 q130 q132) (Tropic.X.NF.atom q5 q10) :); have q134 := (Tropic.Step.prod_left q5 q10 q13 q12 (Tropic.Op.divRow q5 q10 q11) q133 :); (Tropic.Step.cmp_z q5
     (Scale.v payScale) q12 q6 q1 q134 :) :); have q137 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q136) q64 :); have q150 := (fun (q138 : Tropic.Promo q5 false q22 q21) => have q139 := (Tropic.Mag.ofUnit _ _ q24 _
     (@Tropic.Mag.ofMul q5 _ q14 _ q65 q20 _ q66 q21 _ q67 (@Eq.refl (Hy ℝ) q21) (@Tropic.Step.cmp_link q5 q52 q22 q21 (@Tropic.Step.promo_cmp q5 q22 q21 _ q138) q137)) :); have q140 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ q24 _ (@Tropic.Mag.ofMul q5 _ q10 _ (@Tropic.spot_intro q5 _ 9 q10 25 rfl rfl) q13 _ q46 q12 _ (@Tropic.spot_intro q5 _ 6 q12 25 rfl rfl) (Tropic.Op.divRow q5 q10 q11) (@Tropic.Step.cmp_z q5 _ q12 q6 q1))) _
     (Tropic.Mag.plus _ _ _ _ q139 _ q81) :); have q143 := (fun (q141 : Tropic.Good q5 false false q20) => Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q138) q137 (Tropic.Step.prod_right q5 q14 q20 q21 rfl q141) :);
     have q144 := (Tropic.Mag.weak _ _ _ _ _ _ q66 _ _ q29 (@Job.rate_size _ qi1 m p (ieval d i)) q143 (@Tropic.Mag.rightMark q5 q24 _ _ (Tropic.Mag.rootMark q5 q24)) :); have q145 := (Tropic.Mag.plus _ _ _ _ q144 _
     (@Tropic.Mag.plus q5 _ q24 _ (@Tropic.Mag.weak q5 _ q24 q52 q10 _ (@Tropic.spot_intro q5 _ 9 q10 25 rfl rfl) q22 _ (@Tropic.spot_intro q5 _ 15 q22 25 rfl rfl) (Classical.byContradiction q136) q64 (Tropic.Mag.twoMark q5 q24)) _
     (@Tropic.Mag.weak q5 _ q24 q52 q22 _ (@Tropic.spot_intro q5 _ 15 q22 25 rfl rfl) q21 _ q67 (Tropic.Step.promo_cmp _ _ _ _ q138) q137 (Tropic.Mag.twoMark q5 q24))) :); have q146 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q24 _
     (Tropic.Mag.ofUnit _ _ q24 _ q89) _ q111) _ q145 :); have q147 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q140) _ q146 :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _
     (@Tropic.spot_intro q5 _ 6 q12 25 rfl rfl) q1 q8 _ q147 (@Tropic.checked q5 _ _ 25 rfl rfl) :); have q149 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q38) q148 :); (Tropic.Mag.finish _ _ q149 :) :); have q180 := (fun
     (q50 : ¬Tropic.Promo q5 true q22 q17) => have q158 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q5 q22 true q17 q152 q156 q50) q157 :); have q170 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack q5 q22 false q21 q55 q59 q150)
     (Tropic.X.D.plus _ _ _ _ _ _ q158 q166 q168) q169 :); have q176 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Tropic.X.D.donePos _ _ _ _ q170 q126) q175 :); (Tropic.Step.prod_nz _ _ _ _ rfl q137 q87
     (Tropic.Step.sign_zero _ _ q176 q178) :) :); have q181 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q180) :); have q184 := (Tropic.Mag.ofMul _ _ _ _ q65 _ _ q182 _ _ q183 (@Eq.refl (Hy ℝ) q17)
     (Tropic.Step.cmp_link _ q52 _ _ q181 q137) :); have q185 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q184) _ q81 :); have q186 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q24 _ (@Tropic.Mag.ofMul q5 _ q10 _
     (@Tropic.spot_intro q5 _ 9 q10 25 rfl rfl) q13 _ q46 q12 _ (@Tropic.spot_intro q5 _ 6 q12 25 rfl rfl) (@Tropic.Op.divRow q5 q10 q11) (@Tropic.Step.cmp_z q5 _ q12 q6 q1))) _ q185 :); have q189 := (fun
     (q187 : Tropic.Good q5 false false q15) => Tropic.Step.cmp_link _ q52 _ _ q181 q137 (Tropic.Step.prod_right q5 q14 q15 q17 rfl q187) :); have q190 := (Tropic.Mag.weak _ _ _ _ _ _ q182 _ _ q29 (@Job.rate_size _ qi1 m p (ieval d j)) q189
     (@Tropic.Mag.rightMark q5 q24 _ _ (Tropic.Mag.rootMark q5 q24)) :); have q191 := (Tropic.Mag.plus _ _ _ _ q190 _ (@Tropic.Mag.plus q5 _ q24 _ (@Tropic.Mag.weak q5 _ q24 q52 q10 _ (@Tropic.spot_intro q5 _ 9 q10 25 rfl rfl) q22 _
     (@Tropic.spot_intro q5 _ 15 q22 25 rfl rfl) (Classical.byContradiction q136) q64 (Tropic.Mag.twoMark q5 q24)) _ (@Tropic.Mag.weak q5 _ q24 q52 q22 _ (@Tropic.spot_intro q5 _ 15 q22 25 rfl rfl) q17 _ q183 q181 q137
     (Tropic.Mag.twoMark q5 q24))) :); have q192 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q24 _ (Tropic.Mag.ofUnit _ _ q24 _ q89) _ q111) _ q191 :); have q193 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q49 _ q186) _ q192 :); have q194 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q5 _ 6 q12 25 rfl rfl) q1 q8 _ q193 (@Tropic.checked q5 _ _ 25 rfl rfl) :);
     have q195 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q38) q194 :); (Tropic.Mag.finish _ _ q195 :)
   exact Classical.byContradiction q196)

theorem legal_div_denom :
    Legal (fun (d : Menu p) (y : z.G.R) => y / d.denom) := by
  simp only [div_eq_mul_inv]
  change Legal (fun (d : Menu p) (y : z.G.R) => y * Scale.invNZ d.denom d.denom_pos.ne')
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a =>
              Plot.app (Plot.app (Scale.legal_mul J_1) ‹Plot x_1›)
                (Plot.app
                  (Plot.app (Scale.legal_invNZ J_1)
                    (Plot.app (legal_denom J_1)
                      (Plot.app (Plot.asLegal ‹Plot x› J_1)
                        (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
                  (plot_proof fun i => LT.lt.ne' (denom_pos (x (ieval r i)))))

theorem legal_B : Legal (@B z _ m p) := by unfold B; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (legal_div_denom J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                             (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Scale.legal_neg J_2) (Plot.app (Plot.app (Seat.legal_deficit J_2) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›))
theorem legal_D : Legal (@D z _ m p) := by unfold D; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (legal_div_denom J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                             (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Scale.legal_sum J_2) (legal_auto Page J_2)) (plot_proof fun i => instSmallGPage))
  (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Seat.legal_price J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app
  (Plot.app (Plot.app (legal_ieval J_3) (legal_auto Page J_3)) (legal_auto p.tests J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3)))))) ‹Plot x_3›)) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))

theorem score_B : Score d.B := score_deficit.div d.denom_pos.le
theorem score_D : Score d.D :=
  (Score.sum (hw := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Seat.legal_price J_1) ‹Plot x_1›) (Plot.app (legal_ieval_const d J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
     (legal_ieval_const r J_1) (plot_id J_1))))) fun i => score_price (d i)).div d.denom_pos.le

variable (a : p.Seat)

theorem B_nonpos (U) : d.B a U ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (a.deficit_nonneg _)) d.denom_pos.le

theorem safe_iff (U) : a.Safe U ↔ payScale.Mod (d.B a U).val := by
  unfold Seat.Safe Seat.security B
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := tier z 19
   have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 5) q6) (@Iff.refl _) q3
   have q8 := Tropic.Step.cmp_link q5 (Scale.v compileScale) (Ej 5) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
   let q9 := Tropic.Step.cost q5 (Scale.v compileScale)
   let q10 := Scale.R.val (Seat.deficit a U)
   let q11 := q10 / Scale.R.val q2
   let q12 := Scale.R.val (Scale.res z.G (Ej 19))
   let q13 := Tropic.Op.inv q5 q12
   let q14 := Scale.R.val (denom d)
   let q15 := Tropic.Op.inv q5 q14
   let q16 := -q10
   let q17 := Scale.R.val (-Seat.deficit a U) / q14
   let q18 := q14 / Scale.R.val q2
   have q19 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v compileScale)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Ej 5)
                                         fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 5 (fun h => Ej 14) fun h => q11))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q10) (Tropic.fork q5 8 (fun h => q13) fun h => q14))
     (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q15) fun h => q16) (Tropic.fork q5 12 (fun h => q17) fun h => q18))) }) 4 (Tropic.Step.cost q5 (Ej 5)) 21 rfl rfl
   let q20 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 5)) (Scale.v payScale)
   have q21 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q20)
   have q22 := Tropic.Mag.marked _ _ _ _ _ q19 (Tropic.Mag.rightMark _ _ _ _ q21)
   have q23 := Tropic.Mag.plus _ _ _ _ q22 _ (@Tropic.Mag.weak q5 _ q20 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 21 rfl rfl) _ _ q19 (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.twoMark q5 q20))
   have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q6 21 rfl rfl))) _ q23
   have q25 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v compileScale)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Ej 5)
                                         fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 5 (fun h => Ej 14) fun h => q11))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q10) (Tropic.fork q5 8 (fun h => q13) fun h => q14))
     (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q15) fun h => q16) (Tropic.fork q5 12 (fun h => q17) fun h => q18))) }) 1 q6 21 rfl rfl
   have q26 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v compileScale)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Ej 5)
                                         fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 5 (fun h => Ej 14) fun h => q11))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q10) (Tropic.fork q5 8 (fun h => q13) fun h => q14))
     (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q15) fun h => q16) (Tropic.fork q5 12 (fun h => q17) fun h => q18))) }) 3 (Ej 5) 21 rfl rfl
   have q27 := Tropic.checked q5 ({ base := 21, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v compileScale)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Ej 5)
                                      fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 5 (fun h => Ej 14) fun h => q11))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q10) (Tropic.fork q5 8 (fun h => q13) fun h => q14))
     (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q15) fun h => q16) (Tropic.fork q5 12 (fun h => q17) fun h => q18))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 3))))))) 21 rfl rfl
   have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q26 q7 q8 _ q24 q27
   have q29 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 14 rfl)
   have q30 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 5) (Ej 14) q6) (@Iff.refl _) q29
   have q31 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 21 rfl rfl) _ _ q25 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q30) (@Tropic.Mag.rightMark q5 q20 _ _ (Tropic.Mag.rootMark q5 q20))
   have q32 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v compileScale)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Ej 5)
                                         fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 5 (fun h => Ej 14) fun h => q11))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q10) (Tropic.fork q5 8 (fun h => q13) fun h => q14))
     (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q15) fun h => q16) (Tropic.fork q5 12 (fun h => q17) fun h => q18))) }) 5 (Ej 14) 21 rfl rfl
   have q33 := Tropic.checked q5 ({ base := 21, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v compileScale)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Ej 5)
                                      fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 5 (fun h => Ej 14) fun h => q11))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q10) (Tropic.fork q5 8 (fun h => q13) fun h => q14))
     (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q15) fun h => q16) (Tropic.fork q5 12 (fun h => q17) fun h => q18))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) 21 rfl rfl
   have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q32 q30 q8 _ q31 q33
   let q39 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q40 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q43 := Tropic.X.NF.sub _ (Tropic.Step.zero q5) _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.negRow q5 q10) rfl (Tropic.X.NF.atom q5 q10) q42
   have q44 := Tropic.X.D.good q5 true q16 false q10 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q39) (Tropic.X.NF.atom q5 q10) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Seat.deficit_nonneg z qi1 m p a U))
   let q49 := denom d / q2
   have q50 := Iff.mp (@RTrop.lt z.G 0 q49) (@And.left _ _ (@And.right _ _ (@denom_size z qi1 m p d)))
   have q52 := Iff.mp (@RTrop.lt z.G 0 (denom d)) (@And.left _ _ (@denom_size z qi1 m p d))
   let q53 := @Scale.R.val z.G 0
   have q55 := fun (q51 : ¬Tropic.Good q5 true false q15) => @Iff.mp (q53 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q14) q52 (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q14 q15 rfl _ _)
     (@Tropic.Step.sign_cover q5 q15 q51))
   have q56 := Iff.mp (Tropic.Step.inv_good q5 q14 q15 rfl true false) (Classical.byContradiction q55)
   have q61 := fun (q48 : Tropic.Good q5 false false q13) => have q57 := (Tropic.Step.of_zero q5 q12 true (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q12 q13 rfl _ _) q48) :); have q58 := (Iff.mpr
     (Tropic.Step.inv_good q5 q12 q13 rfl true true) q57 :); have q59 := (Tropic.Step.prod_sign q5 q14 q13 q18 (Tropic.Op.divRow q5 q14 q12) false true q56 q58 :);
     (@Iff.mp (q53 < Scale.R.val q49) (¬Tropic.Good q5 true true q18) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q18) q50 q59 :)
   have q63 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v compileScale)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Ej 5)
                                         fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 5 (fun h => Ej 14) fun h => q11))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q10) (Tropic.fork q5 8 (fun h => q13) fun h => q14))
     (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q15) fun h => q16) (Tropic.fork q5 12 (fun h => q17) fun h => q18))) }) 7 q10 21 rfl rfl
   have q64 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v compileScale)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Ej 5)
                                         fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 5 (fun h => Ej 14) fun h => q11))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q10) (Tropic.fork q5 8 (fun h => q13) fun h => q14))
     (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q15) fun h => q16) (Tropic.fork q5 12 (fun h => q17) fun h => q18))) }) 8 q13 21 rfl rfl
   have q65 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v compileScale)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Ej 5)
                                         fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 5 (fun h => Ej 14) fun h => q11))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q10) (Tropic.fork q5 8 (fun h => q13) fun h => q14))
     (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q15) fun h => q16) (Tropic.fork q5 12 (fun h => q17) fun h => q18))) }) 6 q11 21 rfl rfl
   have q73 := fun (q69 : Tropic.Good q5 false false q14) => have q70 := (Iff.mpr (Tropic.Step.inv_good q5 q14 q15 rfl false false) q69 :); have q71 := (Iff.mp (Tropic.Step.inv_good q5 q14 q15 rfl true true)
     (Tropic.Step.of_zero _ _ true q70) :); (@Iff.mp (q53 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q14) q52 q71 :)
   have q74 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v compileScale)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Ej 5)
                                         fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 5 (fun h => Ej 14) fun h => q11))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q10) (Tropic.fork q5 8 (fun h => q13) fun h => q14))
     (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q15) fun h => q16) (Tropic.fork q5 12 (fun h => q17) fun h => q18))) }) 9 q14 21 rfl rfl
   have q75 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v compileScale)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Ej 5)
                                         fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 5 (fun h => Ej 14) fun h => q11))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q10) (Tropic.fork q5 8 (fun h => q13) fun h => q14))
     (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q15) fun h => q16) (Tropic.fork q5 12 (fun h => q17) fun h => q18))) }) 10 q15 21 rfl rfl
   have q76 := Tropic.Mag.ofInv _ _ _ _ q74 _ _ q75 (@Eq.refl (Hy ℝ) q15) q73
   have q77 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q76)
   have q81 := And.right (@And.right _ _ (@And.right _ _ (@denom_size z qi1 m p d)))
   have q83 := fun (q80 : ¬Tropic.Cmp q5 (Scale.v compileScale) q6 q18) => @Iff.mp _ (¬¬Grow (Scale.v compileScale) 1 (Scale.R.val q49)) (@Iff.refl _) q81 (@Iff.mpr _ _ (@Iff.refl _) q80)
   let q85 := Tropic.Step.two q5
   have q88 := fun (q86 : Tropic.Good q5 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q86)
   have q94 := fun (q84 : Tropic.Cmp q5 q85 q9 q6) => have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q9 21 rfl rfl) _ _ q25 q84 q88 (Tropic.Mag.twoMark q5 (Ej 0)) :); have q90 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q25))) _ q89 :); have q91 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q9 21 rfl rfl) _ q90 (@Tropic.checked q5 _ _ 21 rfl rfl) :);
     have q92 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q25 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7) q91 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q26 q7 q8 _ q92 (@Tropic.checked q5 _ _ 21 rfl rfl) :);
     (Tropic.Mag.finish _ _ q93 :)
   have q95 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v compileScale)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Ej 5)
                                         fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 5 (fun h => Ej 14) fun h => q11))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q10) (Tropic.fork q5 8 (fun h => q13) fun h => q14))
     (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q15) fun h => q16) (Tropic.fork q5 12 (fun h => q17) fun h => q18))) }) 0 q9 21 rfl rfl
   have q96 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v compileScale)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Ej 5)
                                         fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 5 (fun h => Ej 14) fun h => q11))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q10) (Tropic.fork q5 8 (fun h => q13) fun h => q14))
     (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q15) fun h => q16) (Tropic.fork q5 12 (fun h => q17) fun h => q18))) }) 2 (Scale.v compileScale) 21 rfl rfl
   have q97 := Tropic.Mag.weak _ _ _ q85 _ _ q95 _ _ q96 (Tropic.Step.cost_ub _ _ q94) q88 (Tropic.Mag.twoMark q5 q20)
   have q98 := Tropic.Mag.plus _ _ _ _ q97 _ (@Tropic.Mag.weak q5 _ q20 _ _ _ q96 q6 _ q25 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q5 q85 q9 _ (Tropic.Step.cost_ub _ _ q94) q88) (Tropic.Mag.rightMark _ _ _ _ q21))
   have q99 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q20 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q25))) _ q98
   have q100 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q9 21 rfl rfl) _ q99 (@Tropic.checked q5 _ _ 21 rfl rfl)
   have q101 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q5 _ 13 q18 21 rfl rfl) (Classical.byContradiction q83) q8 q100
   let q119 := q53 - q10
   have q128 := Tropic.X.D.good q5 true q119 false q10 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q39) (Tropic.X.NF.atom q5 q10) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Seat.deficit_nonneg z qi1 m p a U))
   have q129 := Tropic.X.NF.sub q5 (Tropic.Step.zero q5) q10 q119 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q39) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
     (⟨0, 1, 0⟩) q39) (Tropic.Op.subRow q5 (Tropic.Step.zero q5) q10) rfl (Tropic.X.NF.atom q5 q10) q42
   have q135 := fun (q133 : Tropic.Good q5 false false q15) => @Iff.mp (q53 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q14) q52 (@Iff.mp _ _ (Tropic.Step.inv_good q5 q14 q15 rfl true true)
     (@Tropic.Step.of_zero q5 q15 _ q133))
   have q143 := Tropic.Mag.ofUnit _ _ q20 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q14 _ q74 q13 _ q64 q18 _ (@Tropic.spot_intro q5 _ 13 q18 21 rfl rfl) (Tropic.Op.divRow q5 q14 q12) (@Tropic.Step.prod_nz q5 q14 q13 q18
     (Tropic.Op.divRow q5 q14 q12) q73 q61)))
   have q144 := And.left (@And.right _ _ (@And.right _ _ (@denom_size z qi1 m p d)))
   have q145 := Tropic.Step.prod_nz q5 q14 q13 q18 (Tropic.Op.divRow q5 q14 q12) q73 q61
   have q146 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 13 q18 21 rfl rfl) _ _ q25 q144 q145 q100
   have q160 := fun (q1 : ¬(Scale.Mod payScale (Scale.R.val (Seat.deficit a U / q2)) ↔ Scale.Mod payScale (Scale.R.val (-Seat.deficit a U / denom d)))) => have q115 := (fun (q35 : Tropic.Cmp q5 (Scale.v payScale) q11 q6) => have q37 := (fun
     (q36 : Tropic.Cmp q5 (Scale.v payScale) q17 q6) => q1 (@Tropic.Op.iffPos _ _ q35 q36) :); have q47 := (fun (q38 : Tropic.Good q5 false false q10) => have q41 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q5 _ q16 _ q10 _
     (@Tropic.X.NF.atom q5 q10) (@Tropic.Step.of_zero q5 q10 _ q38)) q40 :); have q45 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q41 q43) (Tropic.X.D.doneNeg _ _ _ _ _ q44 q43 q40) :);
     have q46 := (Tropic.Step.prod_left q5 q16 q15 q17 (Tropic.Op.divRow q5 q16 q14) q45 :); (Tropic.Step.cmp_z _ _ _ _ q37 q46 :) :); have q62 := (Tropic.Step.prod_nz q5 q10 q13 q11 (Tropic.Op.divRow q5 q10 q12) q47 q61 :);
     have q66 := (Tropic.Mag.ofMul _ _ _ _ q63 _ _ q64 _ _ q65 (Tropic.Op.divRow q5 q10 q12) q62 :); have q67 := (Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q66) :); have q68 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ q20 _ (@Tropic.Mag.ofOne q5 _ _ q25)) _ q67 :); have q78 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q20 _ q11 _ q65 q6 _ q25 q35 q62 (@Tropic.Mag.rightMark q5 q20 _ _
     (Tropic.Mag.rootMark q5 q20))) _ q77 :); have q79 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q20 _ (@Tropic.Mag.ofMul q5 _ q16 _ (@Tropic.spot_intro q5 _ 11 q16 21 rfl rfl) q15 _ q75 q17 _
     (@Tropic.spot_intro q5 _ 12 q17 21 rfl rfl) (Tropic.Op.divRow q5 q16 q14) (@Tropic.Step.cmp_z q5 _ q17 q6 q37))) _ (@Tropic.Mag.ofUnit q5 _ q20 _ (@Tropic.Mag.ofMul q5 _ q14 _ q74 q13 _ q64 q18 _
     (@Tropic.spot_intro q5 _ 13 q18 21 rfl rfl) (Tropic.Op.divRow q5 q14 q12) (@Tropic.Step.prod_nz q5 q14 q13 q18 (Tropic.Op.divRow q5 q14 q12) q73 q61))) :); have q106 := (fun (q102 : ¬Tropic.Cmp q5 q85 q16 q10) =>
     have q103 := (Tropic.X.D.small q5 false q16 true q10 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q39) (Tropic.X.NF.atom q5 q10) q102 :); have q104 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q103 q40) q43 :); have q105 := (Tropic.Step.prod_left q5 q16 q15 q17 (Tropic.Op.divRow q5 q16 q14) q104 :); (Tropic.Step.cmp_z _ _ _ _ q37 q105 :) :); have q109 := (fun
     (q107 : Tropic.Good q5 false false q16) => have q108 := (Tropic.Step.prod_left q5 q16 q15 q17 (Tropic.Op.divRow q5 q16 q14) q107 :); (Tropic.Step.cmp_z _ _ _ _ q37 q108 :) :); have q110 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 11 q16 21 rfl rfl) _ _ q63 (Classical.byContradiction q106) q109 (Tropic.Mag.twoMark q5 q20) :); have q111 := (Tropic.Mag.plus _ _ _ _ q79 _ (Tropic.Mag.plus _ _ _ _ q101 _ q110) :);
     have q112 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q68 _ q78) _ q111 :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q5 _ 12 q17 21 rfl rfl) q37 q8 _ q112
     (@Tropic.checked q5 _ _ 21 rfl rfl) :); have q114 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q28 q34) q113 :); (Tropic.Mag.finish _ _ q114 :) :); have q116 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q20 _
     (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q25))) _ (@Tropic.Mag.ofUnit q5 _ q20 _ (@Tropic.Mag.ofMul q5 _ q10 _ q63 q13 _ q64 q11 _ q65 (Tropic.Op.divRow q5 q10 q12) (@Tropic.Step.cmp_z q5 _ q11 q6 q115))) :);
     have q122 := (fun (q120 : q53 = q10) => have q121 := (Tropic.Step.prod_left q5 q10 q13 q11 (Tropic.Op.divRow q5 q10 q12) (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q10) q120) :); (Tropic.Step.cmp_z _ _ _ _ q115 q121 :) :);
     have q123 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G 0 (Seat.deficit a U)) (Iff.mpr (Iff.refl (¬q53 = q10)) q122) :); have q125 := (fun (q118 : ¬Tropic.Cmp q5 (Scale.v z.G) q6 q119) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 q119)
     (@Iff.refl _) q123 (@Iff.mpr _ _ (@Iff.refl _) q118) :); have q132 := (fun (q117 : Tropic.Good q5 false false q16) => have q126 := (Tropic.X.D.good q5 true q119 true q10 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q39)
     (Tropic.X.NF.atom q5 q10) (@Tropic.X.D.doneNeg q5 _ q10 _ _ (@Tropic.X.D.good q5 _ q10 _ q16 _ q43 (@Tropic.Step.of_zero q5 q16 _ q117)) (Tropic.X.NF.atom q5 q10) q42) :); have q127 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q126 q40) (@Tropic.X.NF.sub q5 _ q10 q119 _ _ _ (@Tropic.Op.subRow q5 _ q10) rfl (Tropic.X.NF.atom q5 q10) q42) :); have q130 := (Tropic.Step.sign_zero _ _ q127
     (Tropic.X.D.doneNeg _ _ _ _ _ q128 q129 q40) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q125) q8 q130 :) :); have q136 := (Tropic.Step.prod_nz q5 q16 q15 q17 (Tropic.Op.divRow q5 q16 q14) q132 q135 :);
     have q137 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q5 _ 11 q16 21 rfl rfl) _ _ q75 _ _ (@Tropic.spot_intro q5 _ 12 q17 21 rfl rfl) (Tropic.Op.divRow q5 q16 q14) q136 :); have q138 := (Tropic.Mag.ofUnit _ _ q20 _
     (Tropic.Mag.negUnit _ _ _ q137) :); have q139 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q20 _ q76) _ q138 :); have q141 := (fun (q140 : ¬Tropic.Cmp q5 (Scale.v payScale) q17 q6) => q1 (@Tropic.Op.iffNeg _ _ q115 q140) :);
     have q142 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 12 q17 21 rfl rfl) _ _ q25 (Classical.byContradiction q141) q136 (@Tropic.Mag.rightMark q5 q20 _ _ (Tropic.Mag.rootMark q5 q20)) :); have q151 := (fun
     (q147 : ¬Tropic.Cmp q5 q85 q10 q16) => have q148 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q43 q147) q42 :); have q149 := (Tropic.X.D.donePos _ _ _ _ q148 (Tropic.X.NF.atom q5 q10) :);
     have q150 := (Tropic.Step.prod_left q5 q10 q13 q11 (Tropic.Op.divRow q5 q10 q12) q149 :); (Tropic.Step.cmp_z _ _ _ _ q115 q150 :) :); have q154 := (fun (q152 : Tropic.Good q5 false false q10) =>
     have q153 := (Tropic.Step.prod_left q5 q10 q13 q11 (Tropic.Op.divRow q5 q10 q12) q152 :); (Tropic.Step.cmp_z _ _ _ _ q115 q153 :) :); have q155 := (Tropic.Mag.weak _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q5 _ 11 q16 21 rfl rfl)
     (Classical.byContradiction q151) q154 (Tropic.Mag.twoMark q5 q20) :); have q156 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q142 _ q143) _ (Tropic.Mag.plus _ _ _ _ q146 _ q155) :); have q157 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q116 _ q139) _ q156 :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q5 _ 6 q11 21 rfl rfl) q115 q8 _ q157 (@Tropic.checked q5 _ _ 21 rfl rfl) :);
     have q159 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q28 q34) q158 :); (Tropic.Mag.finish _ _ q159 :)
   exact Classical.byContradiction q160)

theorem testCost_nonneg (U) : 0 ≤ d.testCost a U :=
  Scale.sum_nonneg (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (legal_charge J) (Plot.app (Plot.app (Seat.legal_src p J) (legal_auto a J)) (Plot.app (legal_ieval_const d J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app
    (Seat.legal_test J) (legal_auto a J)) (Plot.app (legal_ieval_const d J) ‹Plot x›)) (legal_auto U J))) (fun i => charge_nonneg _)

@[simp] theorem B_bot : d.B a ⊥ = 0 := d.score_B.bot _
@[simp] theorem D_bot : d.D a ⊥ = 0 := d.score_D.bot _
@[simp] theorem B_top : d.B a ⊤ = 0 := by simp [B]

@[simp] theorem testCost_top : d.testCost a ⊤ = 0 := by
  have h (i) : charge m (a.test (d i) ⊤) = 0 := by
    rw [Seat.test_top,(a.bare_src _).charge_top]
  simp only [testCost,h,Scale.sum_const,mul_zero]

theorem D_formula (U) :
    d.D a U = d.testCost a ⊥ / d.denom - d.testCost a U / d.denom -
      (d.rate / d.denom) * U.dim := by
  unfold D Seat.price testCost rate
  simp_rw [mul_comm _ U.dim]
  rw [Scale.sum_sub,Scale.sum_sub,Scale.sum_mul]
  · ring
  exacts [fun I => plot_fun fun J r x a => Plot.app (Job.legal_rate p J) (Plot.app (legal_ieval_const d J) ‹Plot x›), fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (legal_charge J) (Plot.app (Plot.app (Seat.legal_src p J)
    (legal_auto a J)) (Plot.app (legal_ieval_const d J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Seat.legal_test J) (legal_auto a J)) (Plot.app (legal_ieval_const d J) ‹Plot x›)) (legal_auto ⊥ J)), fun I => plot_fun fun J r x a_1 =>
    Plot.app (Plot.app (legal_charge J) (Plot.app (Plot.app (Seat.legal_src p J) (legal_auto a J)) (Plot.app (legal_ieval_const d J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Seat.legal_test J) (legal_auto a J)) (Plot.app
    (legal_ieval_const d J) ‹Plot x›)) (legal_auto U J)), fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (legal_charge J) (Plot.app (Plot.app (Seat.legal_src p J) (legal_auto a J)) (Plot.app
    (legal_ieval_const d J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Seat.legal_test J) (legal_auto a J)) (Plot.app (legal_ieval_const d J) ‹Plot x›)) (legal_auto ⊥ J)))) (Plot.app (Plot.app (legal_charge J) (Plot.app (Plot.app
    (Seat.legal_src p J) (legal_auto a J)) (Plot.app (legal_ieval_const d J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Seat.legal_test J) (legal_auto a J)) (Plot.app (legal_ieval_const d J) ‹Plot x›)) (legal_auto U J))), fun I => plot_fun
    fun J r x a_1 => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (Obj.Sub.dim U) J)) (Plot.app (Job.legal_rate p J) (Plot.app (legal_ieval_const d J) ‹Plot x›))]

end Menu

