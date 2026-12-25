-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.XTrop.Residue
public import OAI.NumberTheory.EllipticRank.Flux.Price
public import OAI.NumberTheory.EllipticRank.Flux.Bounds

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

namespace Seat
variable (a : p.Seat)

def leaks (U : a.X.Sub) := Scale.sum fun i => a.leak i U

/-- Security deficit (not normalized). -/
def deficit (U : a.X.Sub) :=
  tier z 21 * charge m U + (2 * m.lip * tier z 20) * a.leaks U

/-- Security deficit normalized per page. -/
def security (U : a.X.Sub) := a.deficit U / tier z 19

theorem legal_leaks : Legal (@leaks z _ m p) := by unfold leaks; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Scale.legal_sum J_1) (legal_auto p.guards J_1)) (plot_proof fun i =>
                                                     instSmallGGuards p)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (legal_leak J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
theorem legal_deficit : Legal (@deficit z _ m p) := by unfold deficit; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Scale.legal_add J_1) (Plot.app (Plot.app (Scale.legal_mul J_1) (legal_auto
                                                         (tier z 21) J_1)) (Plot.app (Plot.app (legal_charge J_1) (Plot.app (legal_X p J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                         (plot_id J_1))))) ‹Plot x_1›))) (Plot.app (Plot.app (Scale.legal_mul J_1) (legal_auto (2 * m.lip * tier z 20) J_1)) (Plot.app (Plot.app (legal_leaks J_1) (Plot.app
  (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))
theorem legal_security : Legal (@security z _ m p) := by unfold security; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Scale.legal_div_const (tier z 19) J_1) (Plot.app (Plot.app (legal_deficit J_1) (Plot.app
  (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)

@[simp] theorem deficit_bot : a.deficit ⊥ = 0 := by
  simp only [deficit,leaks,a.bare.charge_bot,leak_bot,Scale.sum_const,mul_zero,add_zero]
@[simp] theorem deficit_top : a.deficit ⊤ = 0 := by
  simp only [deficit,leaks,a.bare.charge_top,leak_top,Scale.sum_const,mul_zero,add_zero]
@[simp] theorem security_bot : a.security ⊥ = 0 := by simp [security]
@[simp] theorem security_top : a.security ⊤ = 0 := by simp [security]

theorem leaks_nonneg (U) : 0 ≤ a.leaks U :=
  Scale.sum_nonneg (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (legal_leak J) (legal_auto a J)) ‹Plot x›) (legal_auto U J)) (fun i => a.leak_nonneg i _)

theorem leak_le (U) (i) : a.leak i U ≤ a.leaks U :=
  Scale.single_le_sum (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (legal_leak J) (legal_auto a J)) ‹Plot x›) (legal_auto U J)) (fun i => a.leak_nonneg i _) i

theorem deficit_nonneg (U) : 0 ≤ a.deficit U :=
  add_nonneg (mul_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1
                              have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 21) 50 rfl)
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Ej 21
                              let q6 := Tropic.Step.one q4
                              have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Ej 50) q6) (@Iff.refl _) q2
                              have q8 := Tropic.Step.cmp_link q4 (Scale.v z.G) (Ej 50) q6 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                              let q9 := Scale.R.val (Scale.res z.G q5)
                              let q10 := q5 - q9
                              let q11 := Q 510000000
                              let q12 := Tropic.Step.cost q4 q11
                              have q13 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 2 (Tropic.Step.cost q4 q5) 9 rfl rfl
                              have q14 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G))
                              have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                              have q16 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 21 rfl)
                              have q17 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) q5 q6) (@Iff.refl _) q16
                              let q18 := Tropic.Step.two q4
                              have q19 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 1 q5 9 rfl rfl
                              have q20 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G))
                              have q21 := Tropic.Mag.weak _ _ _ q18 _ _ q19 _ _ q13 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q17) q20
                              have q22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q13 q15) _ q21
                              have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 9 rfl rfl))) _ q22
                              have q24 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 0 q6 9 rfl rfl
                              have q25 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 9 1))))))) 9 rfl rfl
                              have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q19 q17 q8 _ q23 q25
                              have q27 := Tropic.Mag.joinOut _ _ _ _ q26 (@Tropic.Mag.forceOut q4 _ _ q5 q6 _ q24 _ _ (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) q7 q8 _ (@Tropic.Mag.weak q4 _ _ _ _ _
                                (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) q6 _ q24 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rightMark q4 _ _ _ q14)) (@Tropic.checked q4 _ _ 9 rfl rfl))
                              have q30 := fun (q28 : ¬Tropic.Cmp q4 (Scale.v z.G) q5 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q4 _ _ _ q27 (@Tropic.Mag.forceOut q4 _ _ _ q6 _ q24 q5 _ q19 q28 q8 _ q23 q25))
                              have q31 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q5) (Classical.byContradiction q30)
                              have q32 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q6 q10) (@Iff.refl _) q31
                              let q36 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                              have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q40 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                (Tropic.X.NF.setup q4))))
                              have q41 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q39 q40
                              have q42 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q9) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q9) q41
                              have q44 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q45 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                              have q46 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q39 q44 q45
                              have q47 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                (Tropic.X.NF.setup q4))))
                              have q48 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q39 q47
                              have q50 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q11)) (Tropic.Op.eqSub q4 (Ej 0) q11) (And.left (And.right (Ej_trigger 0)))
                              have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q52 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                (Tropic.X.NF.setup q4))))
                              have q53 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q51 q52
                              have q54 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q11) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q11) q53
                              have q55 := Tropic.X.D.good _ _ q11 _ _ _ q54 (Tropic.Step.of_zero _ _ false q50)
                              have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q57 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q56 q52
                              have q58 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q5) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q5) q57
                              have q59 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) q5)) (Tropic.Op.leSub q4 (Ej 0) q5) (@And.left _ _ (@Ej_trigger _))
                              have q60 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q61 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q60 q56 q45
                              have q62 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q58 q59) q61
                              have q63 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                              have q64 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5
                                (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))))
                              have q65 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q60 q63 q64
                              have q66 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                (Tropic.X.NF.setup q4))))
                              have q67 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q56 q66
                              have q75 := fun (q73 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Q_large _))
                                (Tropic.Step.of_zero q4 q11 true q73)
                              have q76 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G)) _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q24))
                              have q77 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 5 q12 9 rfl rfl
                              have q78 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G)) _ _ q77
                              have q82 := fun (q80 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q80)
                              have q85 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 6 q11 9 rfl rfl
                              have q86 := @Iff.mp _ (¬Tropic.Cmp q4 q18 q11 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                              have q87 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 9 5)))))) 9 rfl rfl
                              have q89 := fun (q79 : Tropic.Cmp q4 q18 q12 q6) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _ q77 _ _ q24 q79 q82 (Tropic.Mag.rootMark q4 q18) :); have q84 := (Tropic.Mag.plus _ _ _ _
                                (@Tropic.Mag.weak q4 _ q18 q18 q11 _ (@Tropic.spot_intro q4 _ 6 q11 9 rfl rfl) q12 _ q77 (@Tropic.Step.cost_lb q4 q11) q75 (@Tropic.Mag.rootMark q4 q18)) _ q83 :);
                                have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q85 q86 q8 _ q84 q87 :); (Tropic.Mag.finish _ _ q88 :)
                              have q90 := Tropic.Mag.weak _ _ _ q18 _ _ q77 _ _ (@Tropic.spot_intro q4 _ 6 q11 9 rfl rfl) (Tropic.Step.cost_ub _ _ q89) q82 q20
                              have q95 := fun (q1 : ¬0 ≤ tier z 21) => have q35 := (fun (q34 : Tropic.Good q4 true false q9) => q1 (@Iff.mpr _ _ (@RTrop.le _ _ _) q34) :); have q37 := (Tropic.X.D.good q4 true q11 true q9 (@Cash.Proof.leaf
                                (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q36) (Tropic.X.NF.atom q4 q9) (Tropic.Step.sign_cover _ _ q35) :); have q71 := (fun (q33 : ¬Tropic.Promo q4 true q11 q10) =>
                                have q43 := (Tropic.X.D.lack q4 q11 true q10 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q36) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
                                (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))) q42 q33 :); have q49 := (Tropic.X.D.plus _ _ _ _ _ _
                                (Tropic.X.D.negate _ _ _ _ _ q37 q38) (Tropic.X.D.negate _ _ _ _ _ q43 q46) q48 :); have q68 := (Tropic.X.D.plus _ _ _ _ _ _ q49 (Tropic.X.D.plus _ _ _ _ _ _ q55 q62 q65) q67 :);
                                have q69 := (Tropic.X.D.doneNeg _ _ _ _ _ q68 (Tropic.X.NF.atom q4 q11) q51 :); (@Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _
                                (@Q_large _)) q69 :) :); have q72 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71) :); have q91 := (Tropic.Mag.plus _ _ _ _ q90 _ (@Tropic.Mag.weak q4 _ _ q18 q11 _ q85 q10 _
                                (@Tropic.spot_intro q4 _ 4 q10 9 rfl rfl) q72 q75 q20) :); have q92 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q76 _ q78) _ q91 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                (@Tropic.spot_intro q4 _ 4 q10 9 rfl rfl) _ _ q24 q32 (Tropic.Step.cmp_link _ q18 _ _ q72 q75) _ q92 (@Tropic.checked q4 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q93) :)
                              exact Classical.byContradiction q95)) (charge_nonneg _))
    (mul_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q3 := Input.instLightGMarks z
                     have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 16 rfl)
                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                     let q7 := Tropic.Step.one q6
                     have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 14) (Ej 16) q7) (@Iff.refl _) q4
                     have q9 := Tropic.Step.cmp_link q6 (Scale.v (EjS 16)) (Ej 16) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                     let q10 := Ej 20
                     have q11 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 14)) (Ej 16)) q10) (Scale.v z.G))
                     have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                     have q13 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                     let q14 := Scale.R.val (Scale.res z.G q10)
                     let q15 := q10 - q14
                     let q16 := Q 510000000
                     let q17 := Tropic.Step.cost q6 q16
                     have q18 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3
                                                           (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50))
                       (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h => q16))) }) 2 (Tropic.Step.cost q6 (Ej 14)) 9 rfl rfl
                     have q19 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
                     have q20 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 14) q7) (@Iff.refl _) q19
                     let q21 := Tropic.Step.two q6
                     have q22 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3
                                                           (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50))
                       (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h => q16))) }) 1 (Ej 14) 9 rfl rfl
                     have q23 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 14)) (Ej 16)) q10) (Scale.v z.G))
                     have q24 := Tropic.Mag.weak _ _ _ q21 _ _ q22 _ _ q18 (Tropic.Step.cost_lb q6 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q20) q23
                     have q25 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q18 q13) _ q24
                     have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 9 rfl rfl))) _ q25
                     have q27 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3
                                                           (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50))
                       (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h => q16))) }) 0 q7 9 rfl rfl
                     have q28 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3 (fun h =>
                                                        Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50))
                       (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h => q16))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 9 1))))))) 9 rfl rfl
                     have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q22 q20 q9 _ q26 q28
                     have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q27)) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 4 _ 9 rfl rfl)
                       (@Tropic.Mag.rightMark q6 _ _ _ q12)) _ (@Tropic.Mag.weak q6 _ _ q21 _ _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 9 rfl rfl) (@Tropic.Step.cost_lb q6 _)
                       (Tropic.Step.cmp_z _ _ _ _ q8) q23))
                     have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) q8 q9 _ q30 (@Tropic.checked q6 _ _ 9 rfl rfl)
                     have q32 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 20 rfl)
                     have q33 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 16) q10 q7) (@Iff.refl _) q32
                     have q34 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3
                                                           (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50))
                       (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h => q16))) }) 5 q10 9 rfl rfl
                     have q35 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3
                                                           (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50))
                       (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h => q16))) }) 6 (Tropic.Step.cost q6 q10) 9 rfl rfl
                     have q36 := Tropic.Mag.weak _ _ _ q21 _ _ q34 _ _ q35 (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q33) q23
                     have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q10 _ (@Tropic.spot_intro q6 _ 6 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q10 (Tropic.Mag.leftMark _ _ _ _ q11))) _ q36
                     have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q27)) _ q37
                     have q39 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3 (fun h =>
                                                        Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50))
                       (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h => q16))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 9 5))))))) 9 rfl rfl
                     have q40 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q34 q33 q9 _ q38 q39
                     have q41 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q31) q40
                     have q42 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 20) 50 rfl)
                     have q43 := @Iff.mp _ (¬Tropic.Cmp q6 q10 (Ej 50) q7) (@Iff.refl _) q42
                     have q44 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 7 _ 9 rfl rfl) _ _ q27 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q43) (@Tropic.Mag.rightMark q6 _ _ _ q11)
                     have q45 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3
                                                           (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50))
                       (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h => q16))) }) 7 (Ej 50) 9 rfl rfl
                     have q46 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3 (fun h =>
                                                        Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50))
                       (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h => q16))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))))) 9 rfl rfl
                     have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q45 q43 q9 _ q44 q46
                     have q50 := fun (q48 : ¬Tropic.Cmp q6 (Scale.v z.G) q10 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 _ _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q47)
                       (@Tropic.Mag.forceOut q6 _ _ _ q7 _ q27 q10 _ q34 q48 q9 _ q38 q39))
                     have q51 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q10) (Classical.byContradiction q50)
                     have q52 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) q7 q15) (@Iff.refl _) q51
                     let q55 := Scale.R.val m.lip
                     have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q55 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q59 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q6))))
                     have q60 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q58 q59
                     have q61 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 14) q55) (Tropic.X.NF.atom q6 (Ej 14)) (Tropic.X.NF.atom q6 q55) q60
                     have q62 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 14) q55)) (Tropic.Op.leSub q6 (Ej 14) q55) (@And.right _ _ (@lip_size z qi1 m))
                     have q63 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q64 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                     have q65 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q58 q63 q64
                     have q66 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q61 q62) q65
                     have q67 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q55 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q69 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q6))))
                     have q70 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q58 q69
                     have q71 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Ej 0) q16)) (Tropic.Op.eqSub q6 (Ej 0) q16) (And.left (And.right (Ej_trigger 16)))
                     have q72 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q73 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q6))))
                     have q74 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q72 q73
                     have q75 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) q16) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 q16) q74
                     have q76 := Tropic.X.D.good _ _ q16 _ _ _ q75 (Tropic.Step.of_zero _ _ false q71)
                     have q77 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q78 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q77 q73
                     have q79 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) (Ej 14)) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 (Ej 14)) q78
                     have q80 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) (Ej 14))) (Tropic.Op.leSub q6 (Ej 0) (Ej 14)) (@And.left _ _ (@Ej_trigger _))
                     have q81 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q82 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q81 q77 q64
                     have q83 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q79 q80) q82
                     have q84 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                     have q85 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16
                       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q6)))))
                     have q86 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q81 q84 q85
                     have q87 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q6))))
                     have q88 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q77 q87
                     have q92 := fun (q57 : ¬Tropic.Promo q6 true q16 q55) => have q68 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q6 q16 _ q55 _ (Tropic.X.NF.atom q6 q55) q57) q67 :); have q89 := (Tropic.X.D.plus _ _ _ _ _ _
                       (Tropic.X.D.plus _ _ _ _ _ _ q68 q66 q70) (Tropic.X.D.plus _ _ _ _ _ _ q76 q83 q86) q88 :); have q90 := (Tropic.X.D.doneNeg _ _ _ _ _ q89 (Tropic.X.NF.atom q6 q16) q72 :);
                       (@Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q16) (@And.left _ _ (@Q_large _)) q90 :)
                     have q94 := fun (q56 : ¬Tropic.Good q6 true false q55) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q92) (Tropic.Step.sign_cover _ _ q56)
                     have q95 := Tropic.X.D.good q6 true (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q55) false q55 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩)
                       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q55 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q55) (Classical.byContradiction q94)
                     have q96 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q55 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                     have q97 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q96 rfl
                     have q98 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q95 q97) (@Tropic.X.NF.scale q6 q55 _ _ _ 0 2 1 0 rfl (@Tropic.Op.scaleMul q6 _ q55 _ 1 2 rfl (@Tropic.Op.castRow q6 2))
                       (Tropic.X.NF.atom q6 q55) q97)
                     let q99 := Scale.R.val (2 * m.lip) * Scale.R.val (tier z 20)
                     let q103 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                     have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q106 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q107 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q6))))
                     have q108 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q106 q107
                     have q109 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q10 q14) (Tropic.X.NF.atom q6 q10) (Tropic.X.NF.atom q6 q14) q108
                     have q111 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q112 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q106 q111 q64
                     have q113 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q6))))
                     have q114 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q106 q113
                     have q116 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q117 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q116 q73
                     have q118 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) q10) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 q10) q117
                     have q119 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) q10)) (Tropic.Op.leSub q6 (Ej 0) q10) (@And.left _ _ (@Ej_trigger _))
                     have q120 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q81 q116 q64
                     have q121 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q118 q119) q120
                     have q122 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                     have q123 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16
                       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q6)))))
                     have q124 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q81 q122 q123
                     have q125 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q116 q87
                     have q133 := fun (q131 : Tropic.Good q6 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q16) (@And.left _ _ (@Q_large _))
                       (Tropic.Step.of_zero q6 q16 true q131)
                     have q134 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 14)) (Ej 16)) q10) (Scale.v z.G)) _ (@Tropic.Mag.negUnit q6 _ _
                       (@Tropic.Mag.ofOne q6 _ _ q27))
                     have q135 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3
                                                            (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50))
                       (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h => q16))) }) 9 q17 9 rfl rfl
                     have q136 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 14)) (Ej 16)) q10) (Scale.v z.G)) _ _ q135
                     have q140 := fun (q138 : Tropic.Good q6 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q138)
                     have q146 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3
                                                            (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50))
                       (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h => q16))) }) 10 q16 9 rfl rfl
                     have q147 := @Iff.mp _ (¬Tropic.Cmp q6 q21 q16 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                     have q148 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3 (fun h =>
                                                         Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50))
                       (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h => q16))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 9 10))))))) 9 rfl rfl
                     have q150 := fun (q137 : Tropic.Cmp q6 q21 q17 q7) => have q141 := (Tropic.Mag.weak _ _ _ _ _ _ q135 _ _ q27 q137 q140 (Tropic.Mag.rootMark q6 q21) :); have q142 := (Tropic.Mag.plus _ _ _ _
                       (@Tropic.Mag.ofUnit q6 _ q21 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q27))) _ q141 :); have q143 := (Tropic.Mag.forceMark _ _ _ _ _ q135 _ q142 (@Tropic.checked q6 _ _ 9 rfl rfl) :);
                       have q144 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q135 q143) _ (@Tropic.Mag.weak q6 _ q21 q21 q16 _ (@Tropic.spot_intro q6 _ 10 q16 9 rfl rfl) q17 _ q135 (@Tropic.Step.cost_lb q6 q16) q133
                       (Tropic.Mag.rootMark q6 q21)) :); have q145 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q21 _ (@Tropic.Mag.ofOne q6 _ _ q27)) _ q144 :);
                       have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q146 q147 q9 _ q145 q148 :); (Tropic.Mag.finish _ _ q149 :)
                     have q151 := Tropic.Mag.weak _ _ _ q21 _ _ q135 _ _ (@Tropic.spot_intro q6 _ 10 q16 9 rfl rfl) (Tropic.Step.cost_ub _ _ q150) q140 q23
                     have q156 := fun (q1 : ¬0 ≤ 2 * m.lip * tier z 20) => have q102 := (fun (q54 : Tropic.Good q6 true false q14) => have q100 := (Tropic.Step.prod_sign q6 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                       (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q55) q14 q99 rfl false false q98 q54 :); have q101 := (@Iff.mpr _ (Tropic.Good q6 true false q99) (@RTrop.le z.G 0 (2 * m.lip * tier z 20)) q100 :); (q1 q101 :) :);
                       have q104 := (Tropic.X.D.good q6 true q16 true q14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q103) (Tropic.X.NF.atom q6 q14) (Tropic.Step.sign_cover _ _ q102) :); have q129 := (fun
                       (q53 : ¬Tropic.Promo q6 true q16 q15) => have q110 := (Tropic.X.D.lack q6 q16 true q15 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q103)
                       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q109 q53 :);
                       have q115 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q104 q105) (Tropic.X.D.negate _ _ _ _ _ q110 q112) q114 :); have q126 := (Tropic.X.D.plus _ _ _ _ _ _ q115
                       (Tropic.X.D.plus _ _ _ _ _ _ q76 q121 q124) q125 :); have q127 := (Tropic.X.D.doneNeg _ _ _ _ _ q126 (Tropic.X.NF.atom q6 q16) q72 :); (@Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6
                       (Tropic.Step.zero q6) q16) (@And.left _ _ (@Q_large _)) q127 :) :); have q130 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q129) :); have q152 := (Tropic.Mag.plus _ _ _ _ q151 _
                       (@Tropic.Mag.weak q6 _ _ q21 q16 _ q146 q15 _ (@Tropic.spot_intro q6 _ 8 q15 9 rfl rfl) q130 q133 q23) :); have q153 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q134 _ q136) _ q152 :);
                       have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 8 q15 9 rfl rfl) _ _ q27 q52 (Tropic.Step.cmp_link _ q21 _ _ q130 q133) _ q153 (@Tropic.checked q6 _ _ 9 rfl rfl) :);
                       have q155 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q47) q154 :); (Tropic.Mag.finish _ _ q155 :)
                     exact Classical.byContradiction q156)) (a.leaks_nonneg U))

theorem security_nonneg (U) : 0 ≤ a.security U :=
  div_nonneg (a.deficit_nonneg _) (by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1
                                       have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 50 rfl)
                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                       let q5 := Ej 19
                                       let q6 := Tropic.Step.one q4
                                       have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Ej 50) q6) (@Iff.refl _) q2
                                       have q8 := Tropic.Step.cmp_link q4 (Scale.v z.G) (Ej 50) q6 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                                       let q9 := Scale.R.val (Scale.res z.G q5)
                                       let q10 := q5 - q9
                                       let q11 := Q 510000000
                                       let q12 := Tropic.Step.cost q4 q11
                                       have q13 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4
                                         (Tropic.fork q4 3 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 2 (Tropic.Step.cost q4 q5) 9 rfl rfl
                                       have q14 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G))
                                       have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                       have q16 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 19 rfl)
                                       have q17 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) q5 q6) (@Iff.refl _) q16
                                       let q18 := Tropic.Step.two q4
                                       have q19 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4
                                         (Tropic.fork q4 3 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 1 q5 9 rfl rfl
                                       have q20 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G))
                                       have q21 := Tropic.Mag.weak _ _ _ q18 _ _ q19 _ _ q13 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q17) q20
                                       have q22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q13 q15) _ q21
                                       have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 9 rfl rfl))) _ q22
                                       have q24 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4
                                         (Tropic.fork q4 3 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 0 q6 9 rfl rfl
                                       have q25 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                         (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                       have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q19 q17 q8 _ q23 q25
                                       have q27 := Tropic.Mag.joinOut _ _ _ _ q26 (@Tropic.Mag.forceOut q4 _ _ q5 q6 _ q24 _ _ (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) q7 q8 _ (@Tropic.Mag.weak q4 _ _ _ _ _
                                         (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) q6 _ q24 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rightMark q4 _ _ _ q14)) (@Tropic.checked q4 _ _ 9 rfl rfl))
                                       have q30 := fun (q28 : ¬Tropic.Cmp q4 (Scale.v z.G) q5 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q4 _ _ _ q27 (@Tropic.Mag.forceOut q4 _ _ _ q6 _ q24 q5 _ q19 q28 q8 _ q23 q25))
                                       have q31 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q5) (Classical.byContradiction q30)
                                       have q32 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q6 q10) (@Iff.refl _) q31
                                       let q36 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                       have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q40 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps
                                         (Hy ℝ) (Tropic.X.NF.setup q4))))
                                       have q41 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q39 q40
                                       have q42 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q9) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q9) q41
                                       have q44 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q45 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                                       have q46 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q39 q44 q45
                                       have q47 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps
                                         (Hy ℝ) (Tropic.X.NF.setup q4))))
                                       have q48 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q39 q47
                                       have q50 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q11)) (Tropic.Op.eqSub q4 (Ej 0) q11) (And.left (And.right (Ej_trigger 0)))
                                       have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q52 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps
                                         (Hy ℝ) (Tropic.X.NF.setup q4))))
                                       have q53 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q51 q52
                                       have q54 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q11) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q11) q53
                                       have q55 := Tropic.X.D.good _ _ q11 _ _ _ q54 (Tropic.Step.of_zero _ _ false q50)
                                       have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q57 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q56 q52
                                       have q58 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q5) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q5) q57
                                       have q59 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) q5)) (Tropic.Op.leSub q4 (Ej 0) q5) (@And.left _ _ (@Ej_trigger _))
                                       have q60 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩)
                                         (⟨0, 1, 0⟩) rfl
                                       have q61 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q60 q56 q45
                                       have q62 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q58 q59) q61
                                       have q63 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps
                                         (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                         (Tropic.X.NF.setup q4))))
                                       have q64 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                         (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5
                                         (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))))
                                       have q65 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q60 q63 q64
                                       have q66 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps
                                         (Hy ℝ) (Tropic.X.NF.setup q4))))
                                       have q67 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q56 q66
                                       have q75 := fun (q73 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Q_large _))
                                         (Tropic.Step.of_zero q4 q11 true q73)
                                       have q76 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G)) _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q24))
                                       have q77 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4
                                         (Tropic.fork q4 3 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 5 q12 9 rfl rfl
                                       have q78 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G)) _ _ q77
                                       have q82 := fun (q80 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q80)
                                       have q85 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4
                                         (Tropic.fork q4 3 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 6 q11 9 rfl rfl
                                       have q86 := @Iff.mp _ (¬Tropic.Cmp q4 q18 q11 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                       have q87 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                         (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))))) 9 rfl rfl
                                       have q89 := fun (q79 : Tropic.Cmp q4 q18 q12 q6) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _ q77 _ _ q24 q79 q82 (Tropic.Mag.rootMark q4 q18) :); have q84 := (Tropic.Mag.plus _ _ _ _
                                         (@Tropic.Mag.weak q4 _ q18 q18 q11 _ (@Tropic.spot_intro q4 _ 6 q11 9 rfl rfl) q12 _ q77 (@Tropic.Step.cost_lb q4 q11) q75 (@Tropic.Mag.rootMark q4 q18)) _ q83 :);
                                         have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q85 q86 q8 _ q84 q87 :); (Tropic.Mag.finish _ _ q88 :)
                                       have q90 := Tropic.Mag.weak _ _ _ q18 _ _ q77 _ _ (@Tropic.spot_intro q4 _ 6 q11 9 rfl rfl) (Tropic.Step.cost_ub _ _ q89) q82 q20
                                       have q95 := fun (q1 : ¬0 ≤ tier z 19) => have q35 := (fun (q34 : Tropic.Good q4 true false q9) => q1 (@Iff.mpr _ _ (@RTrop.le _ _ _) q34) :); have q37 := (Tropic.X.D.good q4 true q11 true q9
                                         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q36) (Tropic.X.NF.atom q4 q9) (Tropic.Step.sign_cover _ _ q35) :); have q71 := (fun (q33 : ¬Tropic.Promo q4 true q11 q10) =>
                                         have q43 := (Tropic.X.D.lack q4 q11 true q10 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q36) (@Cash.Proof.leaf (Hy ℝ)
                                         (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))) q42 q33 :);
                                         have q49 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q37 q38) (Tropic.X.D.negate _ _ _ _ _ q43 q46) q48 :); have q68 := (Tropic.X.D.plus _ _ _ _ _ _ q49
                                         (Tropic.X.D.plus _ _ _ _ _ _ q55 q62 q65) q67 :); have q69 := (Tropic.X.D.doneNeg _ _ _ _ _ q68 (Tropic.X.NF.atom q4 q11) q51 :); (@Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11)
                                         (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Q_large _)) q69 :) :); have q72 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71) :);
                                         have q91 := (Tropic.Mag.plus _ _ _ _ q90 _ (@Tropic.Mag.weak q4 _ _ q18 q11 _ q85 q10 _ (@Tropic.spot_intro q4 _ 4 q10 9 rfl rfl) q72 q75 q20) :); have q92 := (Tropic.Mag.plus _ _ _ _
                                         (Tropic.Mag.plus _ _ _ _ q76 _ q78) _ q91 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 4 q10 9 rfl rfl) _ _ q24 q32 (Tropic.Step.cmp_link _ q18 _ _ q72 q75) _ q92
                                         (@Tropic.checked q4 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q93) :)
                                       exact Classical.byContradiction q95))

/-- Affordable security. -/
def Safe (U : a.X.Sub) := payScale.Mod (a.security U).val

theorem safe_bot : a.Safe ⊥ := by rw [Safe,security_bot]; (set_option backward.isDefEq.respectTransparency false in
                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                           let q5 := Tropic.Step.zero q4
                                                           have q6 := Tropic.Op.subRow q4 (Scale.v payScale) (Scale.v payScale)
                                                           have q7 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4)
                                                             (Scale.v payScale) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                           have q8 := Tropic.X.NF.sub _ _ _ _ _ _ _ q6 (Tropic.X.NF.atom q4 (Scale.v payScale)) (Tropic.X.NF.atom q4 (Scale.v payScale)) q7
                                                           have q9 := Tropic.Op.eqSub q4 (Scale.v payScale) (Scale.v payScale)
                                                           have q10 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Scale.v payScale) (Scale.v payScale))) q9 rfl
                                                           have q11 := Tropic.X.D.good _ _ q5 _ _ _ q8 (Tropic.Step.of_zero _ _ false q10)
                                                           have q12 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0)
                                                             (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                           have q13 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) (Ej 0)) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 (Ej 0)) q12
                                                           have q14 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 0))) (Tropic.Op.leSub q4 (Ej 0) (Ej 0)) (@And.left _ _ (@Ej_trigger _))
                                                           have q15 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                                                           have q16 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q5 _ _ _ q13 q14) q15
                                                           have q17 := Tropic.X.D.doneNeg _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q16 rfl q15
                                                           have q18 := Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q11 rfl) q17
                                                           have q19 := fun (q2 : ¬Tropic.Cmp q4 (Scale.v payScale) q5 (Tropic.Step.one q4)) => Tropic.Step.cmp_z _ _ _ _ q2 q18
                                                           have q20 := fun (q1 : @Not (@Scale.Mod payScale (@Scale.R.val z.G 0))) => q1 (Classical.byContradiction q19)
                                                           exact Classical.byContradiction q20)
theorem safe_top : a.Safe ⊤ := by rw [Safe,security_top]; (set_option backward.isDefEq.respectTransparency false in
                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                           let q5 := Tropic.Step.zero q4
                                                           have q6 := Tropic.Op.subRow q4 (Scale.v payScale) (Scale.v payScale)
                                                           have q7 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4)
                                                             (Scale.v payScale) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                           have q8 := Tropic.X.NF.sub _ _ _ _ _ _ _ q6 (Tropic.X.NF.atom q4 (Scale.v payScale)) (Tropic.X.NF.atom q4 (Scale.v payScale)) q7
                                                           have q9 := Tropic.Op.eqSub q4 (Scale.v payScale) (Scale.v payScale)
                                                           have q10 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Scale.v payScale) (Scale.v payScale))) q9 rfl
                                                           have q11 := Tropic.X.D.good _ _ q5 _ _ _ q8 (Tropic.Step.of_zero _ _ false q10)
                                                           have q12 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0)
                                                             (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                           have q13 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) (Ej 0)) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 (Ej 0)) q12
                                                           have q14 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 0))) (Tropic.Op.leSub q4 (Ej 0) (Ej 0)) (@And.left _ _ (@Ej_trigger _))
                                                           have q15 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                                                           have q16 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q5 _ _ _ q13 q14) q15
                                                           have q17 := Tropic.X.D.doneNeg _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q16 rfl q15
                                                           have q18 := Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q11 rfl) q17
                                                           have q19 := fun (q2 : ¬Tropic.Cmp q4 (Scale.v payScale) q5 (Tropic.Step.one q4)) => Tropic.Step.cmp_z _ _ _ _ q2 q18
                                                           have q20 := fun (q1 : @Not (@Scale.Mod payScale (@Scale.R.val z.G 0))) => q1 (Classical.byContradiction q19)
                                                           exact Classical.byContradiction q20)

end Seat

set_option maxHeartbeats 4000000 in
theorem Seat.Safe.sync {U : (p.deck I).X.Sub} (h : (p.deck I).Safe U) :
    p.Sync U := by
  let a := p.deck I
  unfold Safe security deficit at h
  change payScale.Mod ((tier z 21 * charge m U +
    (2 * m.lip * tier z 20) * a.leaks U) / tier z 19).val at h
  have hl := a.leaks_nonneg U
  constructor
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := Input.instLightGMarks z
     let q3 := Scale.R.val (charge m U)
     have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 16 rfl)
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.one q6
     have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 14) (Ej 16) q7) (@Iff.refl _) q4
     have q9 := Tropic.Step.cmp_link q6 (Scale.v (EjS 16)) (Ej 16) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
     let q10 := Ej 0
     let q11 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q10 (Ej 14)) (Ej 16)
     let q12 := Ej 19
     let q13 := Ej 20
     let q14 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q11 (Ej 17)) q12) q13
     let q15 := Ej 21
     let q16 := Scale.v z.G
     let q17 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q14 q15) q16
     have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q17)
     have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
     have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
     have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
     let q22 := Scale.R.val (Scale.res z.G q12)
     let q23 := q12 - q22
     let q24 := Q 510000000
     let q25 := Scale.R.val (Scale.res z.G q13)
     let q26 := q13 - q25
     let q27 := Scale.R.val (Scale.res z.G q15)
     let q28 := q15 - q27
     let q29 := Tropic.Step.cost q6 (Scale.v synchScale)
     let q30 := Tropic.Step.cost q6 (Scale.v payScale)
     let q31 := Scale.R.val (tier z 21) * Scale.R.val (charge m U)
     have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q33 := 2 * m.lip * tier z 20
     let q34 := q33 * leaks a U
     let q35 := Scale.R.val (tier z 21 * charge m U) + Scale.R.val q34
     have q36 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                           q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 2 (Tropic.Step.cost q6 (Ej 14)) 25 rfl rfl
     have q37 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
     have q38 := @Iff.mp _ (¬Tropic.Cmp q6 q10 (Ej 14) q7) (@Iff.refl _) q37
     let q39 := Tropic.Step.two q6
     have q40 := Tropic.Mag.weak _ _ _ q39 _ _ (@Tropic.spot_intro q6 _ 1 _ 25 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q6 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q6 q17)
     have q41 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q36 q21) _ q40
     have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 25 rfl rfl))) _ q41
     have q43 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                           q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 0 q7 25 rfl rfl
     have q44 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                           q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 1 (Ej 14) 25 rfl rfl
     have q45 := Tropic.checked q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                        (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                        (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                        Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val (tier z 19))))) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))))) 25 rfl rfl
     have q46 := Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q44 q38 q9 _ q42 q45
     have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ (@Tropic.Mag.ofOne q6 _ _ q43)) _ (@Tropic.Mag.plus q6 _ q17 _ (@Tropic.Mag.marked q6 _ q17 _ _ (@Tropic.spot_intro q6 _ 4 _ 25 rfl rfl)
       (@Tropic.Mag.rightMark q6 q17 _ _ q20)) _ (@Tropic.Mag.weak q6 _ q17 q39 _ _ (@Tropic.spot_intro q6 _ 3 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 25 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q8)
       (Tropic.Mag.twoMark q6 q17)))
     have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ (@Tropic.spot_intro q6 _ 3 _ 25 rfl rfl) q8 q9 _ q47 (@Tropic.checked q6 _ _ 25 rfl rfl)
     have q49 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 17 rfl)
     have q50 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 16) (Ej 17) q7) (@Iff.refl _) q49
     have q51 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                           q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 5 (Ej 17) 25 rfl rfl
     have q52 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                           q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 6 (Tropic.Step.cost q6 (Ej 17)) 25 rfl rfl
     have q53 := Tropic.Mag.weak _ _ _ q39 _ _ q51 _ _ q52 (Tropic.Step.cost_lb q6 (Ej 17)) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q6 q17)
     have q54 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q17 _ _ (@Tropic.spot_intro q6 _ 6 _ 25 rfl rfl) (@Tropic.Mag.rightMark q6 q17 q11 _ (Tropic.Mag.leftMark _ _ _ _ q19))) _ q53
     have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ (@Tropic.Mag.ofOne q6 _ _ q43)) _ q54
     have q56 := Tropic.checked q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                        (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                        (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                        Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val (tier z 19))))) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))))) 25 rfl rfl
     have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q51 q50 q9 _ q55 q56
     have q58 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q48) q57
     have q59 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 19 rfl)
     have q60 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 17) q12 q7) (@Iff.refl _) q59
     have q61 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                           q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 7 q12 25 rfl rfl
     have q62 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                           q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 8 (Tropic.Step.cost q6 q12) 25 rfl rfl
     have q63 := Tropic.Mag.weak _ _ _ q39 _ _ q61 _ _ q62 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q60) (Tropic.Mag.twoMark q6 q17)
     have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q17 q12 _ (@Tropic.spot_intro q6 _ 8 _ 25 rfl rfl) (@Tropic.Mag.rightMark q6 q17 _ q12 q19)) _ q63
     have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ (@Tropic.Mag.ofOne q6 _ _ q43)) _ q64
     have q66 := Tropic.checked q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                        (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                        (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                        Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val (tier z 19))))) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))))) 25 rfl rfl
     have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q61 q60 q9 _ q65 q66
     have q68 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 20 rfl)
     have q69 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q13 q7) (@Iff.refl _) q68
     have q70 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                           q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 9 q13 25 rfl rfl
     have q71 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                           q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 10 (Tropic.Step.cost q6 q13) 25 rfl rfl
     have q72 := Tropic.Mag.weak _ _ _ q39 _ _ q70 _ _ q71 (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q69) (Tropic.Mag.twoMark q6 q17)
     have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q17 q13 _ (@Tropic.spot_intro q6 _ 10 _ 25 rfl rfl) (@Tropic.Mag.rightMark q6 q17 _ q13 (Tropic.Mag.leftMark _ _ _ _ q18))) _ q72
     have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ (@Tropic.Mag.ofOne q6 _ _ q43)) _ q73
     have q75 := Tropic.checked q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                        (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                        (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                        Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val (tier z 19))))) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))) 25 rfl rfl
     have q76 := Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q70 q69 q9 _ q74 q75
     have q77 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q58 q67) q76
     have q78 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 20) 21 rfl)
     have q79 := @Iff.mp _ (¬Tropic.Cmp q6 q13 q15 q7) (@Iff.refl _) q78
     have q80 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                           q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 11 q15 25 rfl rfl
     have q81 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                           q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 12 (Tropic.Step.cost q6 q15) 25 rfl rfl
     have q82 := Tropic.Mag.weak _ _ _ q39 _ _ q80 _ _ q81 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.twoMark q6 q17)
     have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q17 q15 _ (@Tropic.spot_intro q6 _ 12 _ 25 rfl rfl) (@Tropic.Mag.rightMark q6 q17 q14 q15 q18)) _ q82
     have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ (@Tropic.Mag.ofOne q6 _ _ q43)) _ q83
     have q85 := Tropic.checked q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                        (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                        (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                        Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val (tier z 19))))) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))) 25 rfl rfl
     have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q80 q79 q9 _ q84 q85
     have q87 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 21) 50 rfl)
     have q88 := @Iff.mp _ (¬Tropic.Cmp q6 q15 (Ej 50) q7) (@Iff.refl _) q87
     have q89 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 13 _ 25 rfl rfl) _ _ q43 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q88) (@Tropic.Mag.rightMark q6 q17 _ q16 (Tropic.Mag.rootMark q6 q17))
     have q90 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                           (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                           q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                           Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 13 (Ej 50) 25 rfl rfl
     have q91 := Tropic.checked q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                        (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                        (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                        Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val (tier z 19))))) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 13))))) 25 rfl rfl
     have q92 := Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q90 q88 q9 _ q89 q91
     have q93 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q77 q86) q92
     have q96 := fun (q94 : ¬Tropic.Cmp q6 q16 q12 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q17 _ q16 q93 (@Tropic.Mag.forceOut q6 _ q17 q16 q7 _ q43 q12 _ q61 q94 q9 _ q65 q66))
     have q97 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q12) (Classical.byContradiction q96)
     have q98 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q7 q23) (@Iff.refl _) q97
     have q104 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q14 _ q12 (@Tropic.Mag.leftMark q6 q14 _ q13 (@Tropic.Mag.rootMark q6 q14)))
     have q105 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q104)
     have q106 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q36 q105) _ (@Tropic.Mag.weak q6 _ q14 q39 _ _ q44 _ _ q36 (Tropic.Step.cost_lb q6 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q38) (@Tropic.Mag.twoMark q6 q14))
     have q107 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q43)) _ q106
     have q108 := Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q44 q38 q9 _ q107 q45
     have q109 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q43)) _ (@Tropic.Mag.plus q6 _ q14 _ (@Tropic.Mag.marked q6 _ q14 _ _ (@Tropic.spot_intro q6 _ 4 _ 25 rfl rfl)
       (@Tropic.Mag.rightMark q6 q14 _ _ q104)) _ (@Tropic.Mag.weak q6 _ q14 q39 _ _ (@Tropic.spot_intro q6 _ 3 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 25 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q8)
       (@Tropic.Mag.twoMark q6 q14)))
     have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ (@Tropic.spot_intro q6 _ 3 _ 25 rfl rfl) q8 q9 _ q109 (@Tropic.checked q6 _ _ 25 rfl rfl)
     have q111 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q14 _ q12 (@Tropic.Mag.leftMark q6 q14 _ q13 (@Tropic.Mag.rootMark q6 q14)))
     have q112 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q52 q111) _ (@Tropic.Mag.weak q6 _ q14 q39 _ _ q51 _ _ q52 (Tropic.Step.cost_lb q6 (Ej 17)) (Tropic.Step.cmp_z _ _ _ _ q50) (@Tropic.Mag.twoMark q6 q14))
     have q113 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q43)) _ q112
     have q114 := Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q51 q50 q9 _ q113 q56
     have q115 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q108 q110) q114
     have q116 := Tropic.Mag.marked _ _ _ _ _ q62 (@Tropic.Mag.rightMark q6 q14 _ q12 (@Tropic.Mag.leftMark q6 q14 _ q13 (@Tropic.Mag.rootMark q6 q14)))
     have q117 := Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.weak q6 _ q14 q39 q12 _ q61 _ _ q62 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q60) (@Tropic.Mag.twoMark q6 q14))
     have q118 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q43)) _ q117
     have q119 := Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q61 q60 q9 _ q118 q66
     have q120 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q14 q13 _ q71 (@Tropic.Mag.rightMark q6 q14 _ q13 (@Tropic.Mag.rootMark q6 q14))) _ (@Tropic.Mag.weak q6 _ q14 q39 q13 _ q70 _ _ q71 (Tropic.Step.cost_lb q6 q13)
       (Tropic.Step.cmp_z _ _ _ _ q69) (@Tropic.Mag.twoMark q6 q14))
     have q121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q43)) _ q120
     have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q70 q69 q9 _ q121 q75
     have q123 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q115 q119) q122
     have q127 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q11 _ _ (@Tropic.Mag.rootMark q6 q11))
     have q128 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q36 q127) _ (@Tropic.Mag.weak q6 _ q11 q39 _ _ q44 _ _ q36 (Tropic.Step.cost_lb q6 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q38) (@Tropic.Mag.twoMark q6 q11))
     have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofOne q6 _ _ q43)) _ q128
     have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q44 q38 q9 _ q129 q45
     have q131 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                            q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 4 (Tropic.Step.cost q6 (Ej 16)) 25 rfl rfl
     have q132 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q11)
     have q133 := Tropic.Mag.weak _ _ _ q39 _ _ (@Tropic.spot_intro q6 _ 3 _ 25 rfl rfl) _ _ q131 (Tropic.Step.cost_lb q6 (Ej 16)) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q6 q11)
     have q134 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q131 q132) _ q133
     have q135 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofOne q6 _ _ q43)) _ q134
     have q136 := Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ (@Tropic.spot_intro q6 _ 3 _ 25 rfl rfl) q8 q9 _ q135 (@Tropic.checked q6 _ _ 25 rfl rfl)
     have q139 := fun (q137 : Tropic.Good q6 false false q29) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q137)
     have q146 := fun (q126 : Tropic.Cmp q6 q39 q29 q7) => have q140 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 18 q29 25 rfl rfl) _ _ q43 q126 q139 (Tropic.Mag.twoMark q6 q11) :); have q141 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q43))) _ q140 :); have q142 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 18 q29 25 rfl rfl) _ q141
       (@Tropic.checked q6 _ _ 25 rfl rfl) :); have q143 := (Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ q43 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q50) q142 :);
       have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q51 q50 q9 _ q143 (@Tropic.checked q6 _ _ 25 rfl rfl) :); have q145 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q130 q136) q144 :); (Tropic.Mag.finish _ _ q145 :)
     have q147 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                            q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 18 q29 25 rfl rfl
     have q148 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                            q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 19 (Scale.v synchScale) 25 rfl rfl
     have q149 := Tropic.Mag.weak _ _ _ q39 _ _ q147 _ _ q148 (Tropic.Step.cost_ub _ _ q146) q139 (Tropic.Mag.twoMark q6 q14)
     have q150 := Tropic.Mag.plus _ _ _ _ q149 _ (@Tropic.Mag.weak q6 _ q14 _ _ _ q148 q7 _ q43 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q6 q39 q29 _ (Tropic.Step.cost_ub _ _ q146) q139) q111)
     have q151 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q43))) _ q150
     have q152 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 18 q29 25 rfl rfl) _ q151 (@Tropic.checked q6 _ _ 25 rfl rfl)
     have q159 := fun (q157 : ¬Tropic.Cmp q6 q16 q15 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q17 _ q16 q93 (@Tropic.Mag.forceOut q6 _ q17 q16 q7 _ q43 q15 _ q80 q157 q9 _ q84 q85))
     have q160 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q15) (Classical.byContradiction q159)
     have q161 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q7 q28) (@Iff.refl _) q160
     have q165 := fun (q156 : Tropic.Cmp q6 q39 q15 q28) => have q162 := (Tropic.Step.cmp_link _ _ _ _ q156 (Tropic.Step.cmp_z _ _ _ _ q79) :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 17 q28 25 rfl rfl) _ _ q43 q161 q162 _ (@Tropic.Mag.plus q6 _ q17 _ (@Tropic.Mag.strong q6 _ q17 q13 q7 _ q43 q15 _ q80 q79 q9) _ (@Tropic.Mag.weak q6 _ q17 q39 q15 _ q80 q28 _
       (@Tropic.spot_intro q6 _ 17 q28 25 rfl rfl) q156 (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.twoMark q6 q17))) (@Tropic.checked q6 _ _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q163) :)
     let q166 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q167 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q166)
     have q168 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q166 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q169 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q170 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q168 q169
     have q171 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q15 q27) (Tropic.X.NF.atom q6 q15) (Tropic.X.NF.atom q6 q27) q170
     have q172 := Tropic.X.D.small q6 false q15 false q28 q167 q171 q165
     have q174 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q166 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q175 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q174 q169
     have q177 := fun (q155 : ¬Tropic.Cmp q6 q39 q15 q27) => have q173 := (Tropic.X.D.small q6 false q15 false q27 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q166) (Tropic.X.NF.atom q6 q27) q155 :);
       have q176 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q173 q172 q175) (Tropic.X.NF.atom q6 q15) :); (Tropic.Step.cmp_z _ _ _ _ q79 q176 :)
     have q178 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q177) (Tropic.Step.cmp_z _ _ _ _ q79)
     have q180 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                            q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 23 q27 25 rfl rfl
     have q181 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                            q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 22 q3 25 rfl rfl
     have q182 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                            q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 24 q31 25 rfl rfl
     have q187 := fun (q185 : Tropic.Good q6 false false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q6 true true q24) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q24) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q24 true q185)
     have q189 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                            q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 25 q22 25 rfl rfl
     have q190 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                            q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 26 (Tropic.Op.inv q6 q22) 25 rfl rfl
     have q197 := Tropic.Mag.strong _ _ q17 _ _ _ q43 _ _ (@Tropic.spot_intro q6 _ 15 q24 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q9
     have q201 := fun (q195 : Tropic.Promo q6 true q24 q28) => have q196 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q195) q187 :); have q198 := (Tropic.Mag.plus _ _ _ _ q197 _ (@Tropic.Mag.weak q6 _ q17 q39 q24 _
       (@Tropic.spot_intro q6 _ 15 q24 25 rfl rfl) q28 _ (@Tropic.spot_intro q6 _ 17 q28 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q195) q187 (Tropic.Mag.twoMark q6 q17)) :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 17 q28 25 rfl rfl) _ _ q43 q161 q196 _ q198 (@Tropic.checked q6 _ _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q199) :)
     have q202 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q203 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
     have q204 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q202 q168 q203
     have q205 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q171 q201) q204
     have q207 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q208 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q168 q207
     have q209 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q10 q24)) (Tropic.Op.eqSub q6 q10 q24) (And.left (And.right (Ej_trigger 16)))
     have q210 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q211 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q212 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q210 q211
     have q213 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q10 q24) (Tropic.X.NF.atom q6 q10) (Tropic.X.NF.atom q6 q24) q212
     have q214 := Tropic.X.D.good _ _ q24 _ _ _ q213 (Tropic.Step.of_zero _ _ false q209)
     have q215 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q216 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q215 q211
     have q217 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q10 q15) (Tropic.X.NF.atom q6 q10) (Tropic.X.NF.atom q6 q15) q216
     have q218 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q10 q15)) (Tropic.Op.leSub q6 q10 q15) (@And.left _ _ (@Ej_trigger _))
     have q219 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q220 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q215 q219 q203
     have q221 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q217 q218) q220
     have q222 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q223 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
     have q224 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q222 q219 q223
     have q225 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q226 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q215 q225
     have q230 := fun (q194 : ¬Tropic.Promo q6 true q24 q27) => have q206 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q6 q24 _ q27 _ (Tropic.X.NF.atom q6 q27) q194) q174 :); have q227 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q206 q205 q208) (Tropic.X.D.plus _ _ _ _ _ _ q214 q221 q224) q226 :); have q228 := (Tropic.X.D.doneNeg _ _ _ _ _ q227 (Tropic.X.NF.atom q6 q24) q210 :);
       (@Iff.mp (0 < q24) (¬Tropic.Good q6 true true q24) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q24) (@And.left _ _ (@Q_large _)) q228 :)
     have q232 := fun (q193 : ¬Tropic.Good q6 true false q27) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q230) (Tropic.Step.sign_cover _ _ q193)
     have q233 := Tropic.Step.prod_sign q6 q27 q3 q31 rfl false false (Classical.byContradiction q232) (@Iff.mp _ _ (@RTrop.le _ _ _) (@charge_nonneg z m _ U))
     let q234 := Scale.R.val m.lip
     let q235 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q234
     let q236 := Scale.R.val (2 * m.lip) * Scale.R.val (tier z 20)
     let q237 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q234 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q238 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q239 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q234 (nat_lit 1) q238)
     have q240 := Tropic.Op.scaleMul q6 2 q234 q235 1 2 rfl (Tropic.Op.castRow q6 2)
     have q241 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q237
     have q242 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q241 rfl
     have q243 := Tropic.X.NF.scale q6 q234 q235 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q237) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) q237) 0 2 1 0 rfl q240 (Tropic.X.NF.atom q6 q234) q242
     have q244 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q238
     have q245 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q234 _ _ _ 1 q244
     have q246 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q245 rfl
     have q247 := Tropic.X.NF.mul q6 q235 q25 q236 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) q237) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q238) q239 (@Eq.refl (Hy ℝ) q236) q243
       (Tropic.X.NF.atom q6 q25) q246
     let q248 := Scale.R.val (leaks a U)
     have q249 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q248 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q250 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q25 _ _ _ 1 q249
     have q251 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q234 _ _ _ 1 q250
     have q252 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q251 (@Eq.refl Bool true)
     let q253 := Scale.R.val q33 * q248
     let q254 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q234 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q6) q248 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
     have q255 := Tropic.X.NF.mul q6 q236 q248 q253 q239 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q248 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6)))) q254 rfl q247 (Tropic.X.NF.atom q6 q248) q252
     have q258 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q237 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q259 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q260 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q258 q259
     have q261 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 14) q234) (Tropic.X.NF.atom q6 (Ej 14)) (Tropic.X.NF.atom q6 q234) q260
     have q262 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 14) q234)) (Tropic.Op.leSub q6 (Ej 14) q234) (@And.right _ _ (@lip_size z qi1 m))
     have q263 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q264 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q258 q263 q203
     have q265 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q261 q262) q264
     have q266 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q237 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q268 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q269 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q258 q268
     have q270 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q271 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q272 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q270 q271
     have q273 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q10 (Ej 14)) (Tropic.X.NF.atom q6 q10) (Tropic.X.NF.atom q6 (Ej 14)) q272
     have q274 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q10 (Ej 14))) (Tropic.Op.leSub q6 q10 (Ej 14)) (@And.left _ _ (@Ej_trigger _))
     have q275 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q219 q270 q203
     have q276 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q273 q274) q275
     have q277 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q219 q259
     have q278 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q279 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q277 q278
     have q280 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q270 q225
     have q284 := fun (q257 : ¬Tropic.Promo q6 true q24 q234) => have q267 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q6 q24 _ q234 _ (Tropic.X.NF.atom q6 q234) q257) q266 :); have q281 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q267 q265 q269) (Tropic.X.D.plus _ _ _ _ _ _ q214 q276 q279) q280 :); have q282 := (Tropic.X.D.doneNeg _ _ _ _ _ q281 (Tropic.X.NF.atom q6 q24) q210 :);
       (@Iff.mp (0 < q24) (¬Tropic.Good q6 true true q24) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q24) (@And.left _ _ (@Q_large _)) q282 :)
     have q286 := fun (q256 : ¬Tropic.Good q6 true false q234) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q284) (Tropic.Step.sign_cover _ _ q256)
     have q287 := Tropic.X.D.good q6 true q235 false q234 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q237) (Tropic.X.NF.atom q6 q234) (Classical.byContradiction q286)
     have q288 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q287 q242) q243
     have q294 := fun (q292 : ¬Tropic.Cmp q6 q16 q13 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q17 _ q16 q93 (@Tropic.Mag.forceOut q6 _ q17 q16 q7 _ q43 q13 _ q70 q292 q9 _ q74 q75))
     have q295 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q13) (Classical.byContradiction q294)
     have q296 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q7 q26) (@Iff.refl _) q295
     have q300 := fun (q291 : Tropic.Promo q6 true q24 q26) => have q297 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q291) q187 :); have q298 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 16 q26 25 rfl rfl) _ _ q43 q296 q297 _ (@Tropic.Mag.plus q6 _ q17 _ q197 _ (@Tropic.Mag.weak q6 _ q17 q39 q24 _ (@Tropic.spot_intro q6 _ 15 q24 25 rfl rfl) q26 _ (@Tropic.spot_intro q6 _ 16 q26 25 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q291) q187 (Tropic.Mag.twoMark q6 q17))) (@Tropic.checked q6 _ _ 25 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q298) :)
     have q301 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q238 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q302 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q303 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q301 q302
     have q304 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q13 q25) (Tropic.X.NF.atom q6 q13) (Tropic.X.NF.atom q6 q25) q303
     have q305 := Tropic.X.D.lack q6 q24 true q26 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps
       (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q238)) q304 q300
     have q306 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q307 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q306 q301 q203
     have q308 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q238 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q310 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q311 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q301 q310
     have q313 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q314 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q313 q211
     have q315 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q10 q13) (Tropic.X.NF.atom q6 q10) (Tropic.X.NF.atom q6 q13) q314
     have q316 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q10 q13)) (Tropic.Op.leSub q6 q10 q13) (@And.left _ _ (@Ej_trigger _))
     have q317 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q313 q219 q203
     have q318 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q315 q316) q317
     have q319 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q320 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
     have q321 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q319 q219 q320
     have q322 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q313 q225
     have q326 := fun (q290 : ¬Tropic.Promo q6 true q24 q25) => have q309 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q6 q24 _ q25 _ (Tropic.X.NF.atom q6 q25) q290) q308 :); have q312 := (Tropic.X.D.plus _ _ _ _ _ _ q309
       (Tropic.X.D.negate _ _ _ _ _ q305 q307) q311 :); have q323 := (Tropic.X.D.plus _ _ _ _ _ _ q312 (Tropic.X.D.plus _ _ _ _ _ _ q214 q318 q321) q322 :); have q324 := (Tropic.X.D.doneNeg _ _ _ _ _ q323 (Tropic.X.NF.atom q6 q24) q210 :);
       (@Iff.mp (0 < q24) (¬Tropic.Good q6 true true q24) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q24) (@And.left _ _ (@Q_large _)) q324 :)
     have q328 := fun (q289 : ¬Tropic.Good q6 true false q25) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q326) (Tropic.Step.sign_cover _ _ q289)
     have q329 := Tropic.Step.prod_sign q6 q235 q25 q236 rfl false false q288 (Classical.byContradiction q328)
     have q330 := Tropic.Step.prod_sign q6 q236 q248 q253 rfl false false q329 (@Iff.mp _ _ (@RTrop.le _ _ _) hl)
     have q331 := Tropic.X.D.good q6 true q31 false q253 q254 q255 q330
     let q332 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) q166)
     have q333 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q6) q166
     have q334 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q3 _ _ _ 1 q333
     have q335 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q334 rfl
     have q336 := Tropic.X.NF.mul q6 q27 q3 q31 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q166) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) q332 (@Eq.refl (Hy ℝ) q31) (Tropic.X.NF.atom q6 q27) (Tropic.X.NF.atom q6 q3) q335
     have q337 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q332 q254
     let q338 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q254 q332
     have q339 := Tropic.X.NF.add q6 q31 q253 q35 q332 q254 q338 rfl q336 q255 q337
     have q340 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q234 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q6) q248 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q341 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) q166) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q342 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q340 q341 q203
     have q344 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) q166))
     have q345 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q340 q344
     have q346 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) q166) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q363 := fun (q361 : Tropic.Good q6 false false q30) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q361)
     have q369 := fun (q360 : Tropic.Cmp q6 q39 q30 q7) => have q364 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 20 q30 25 rfl rfl) _ _ q43 q360 q363 (Tropic.Mag.twoMark q6 q10) :); have q365 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q6 _ q10 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q43))) _ q364 :); have q366 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 20 q30 25 rfl rfl) _ q365 (@Tropic.checked q6 _ _ 25 rfl
       (@Eq.refl Bool true)) :); have q367 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ q43 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q38) q366 :); have q368 := (Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q44 q38 q9 _ q367
       (@Tropic.checked q6 _ _ 25 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q368 :)
     have q370 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                            q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 20 q30 25 rfl rfl
     have q371 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 14) fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 4
                                            (Tropic.fork q6 3 (fun h => Ej 16) fun h => Tropic.Step.cost q6 (Ej 16)) (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h =>
                                            q12) (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 q12) fun h => q13)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q13) fun h => q15) (Tropic.fork q6 12 (fun h =>
                                            Tropic.Step.cost q6 q15) fun h => Ej 50)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q24) fun h => q26)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => q28) fun h => q29) (Tropic.fork q6 19 (fun h => Scale.v synchScale) fun h => q30))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Scale.v payScale) fun h => q3) (Tropic.fork q6 23
       (fun h => q27) fun h => q31)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q22) fun h => Tropic.Op.inv q6 q22) (Tropic.fork q6 27 (fun h => q35) fun h => Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val
       (tier z 19))))) }) 21 (Scale.v payScale) 25 rfl rfl
     have q372 := Tropic.Mag.weak _ _ _ q39 _ _ q370 _ _ q371 (Tropic.Step.cost_ub _ _ q369) q363 (Tropic.Mag.twoMark q6 q14)
     have q373 := Tropic.Mag.plus _ _ _ _ q372 _ (@Tropic.Mag.weak q6 _ q14 _ _ _ q371 q7 _ q43 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q6 q39 q30 _ (Tropic.Step.cost_ub _ _ q369) q363) q105)
     have q374 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q43))) _ q373
     have q375 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 20 q30 25 rfl rfl) _ q374 (@Tropic.checked q6 _ _ 25 rfl (@Eq.refl Bool true))
     let q382 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q384 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q385 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q386 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q385) q382
     have q387 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q385 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q388 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q382
     have q389 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q387 q388
     have q390 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 q22) (Tropic.X.NF.atom q6 q12) (Tropic.X.NF.atom q6 q22) q389
     have q391 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q392 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q385)
     have q393 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q391 q392
     have q398 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q17 q39 q29 _ q147 _ _ q148 (Tropic.Step.cost_ub _ _ q146) q139 (Tropic.Mag.twoMark q6 q17)) _ (@Tropic.Mag.weak q6 _ q17 _ _ _ q148 q7 _ q43 (@And.left _ _ (@EjS_cmp _))
       (@Tropic.Step.cmp_link q6 q39 q29 _ (Tropic.Step.cost_ub _ _ q146) q139) (@Tropic.Mag.rightMark q6 q17 q11 _ (Tropic.Mag.leftMark _ _ _ _ q19)))
     have q399 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q43))) _ q398
     have q400 := Tropic.Mag.forceMark _ _ _ _ _ q147 _ q399 (@Tropic.checked q6 _ _ 25 rfl (@Eq.refl Bool true))
     have q404 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q17 q39 q30 _ q370 _ _ q371 (Tropic.Step.cost_ub _ _ q369) q363 (Tropic.Mag.twoMark q6 q17)) _ (@Tropic.Mag.weak q6 _ q17 _ _ _ q371 q7 _ q43 (@And.left _ _ (@EjS_cmp _))
       (@Tropic.Step.cmp_link q6 q39 q30 _ (Tropic.Step.cost_ub _ _ q369) q363) q21)
     have q405 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q17 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q43))) _ q404
     have q406 := Tropic.Mag.forceMark _ _ _ _ _ q370 _ q405 (@Tropic.checked q6 _ _ 25 rfl (@Eq.refl Bool true))
     have q417 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q385 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q418 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q387 q384 q203
     have q420 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q421 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q387 q420
     have q423 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q391 q211
     have q424 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q10 q12) (Tropic.X.NF.atom q6 q10) (Tropic.X.NF.atom q6 q12) q423
     have q425 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q10 q12)) (Tropic.Op.leSub q6 q10 q12) (@And.left _ _ (@Ej_trigger _))
     have q426 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q391 q219 q203
     have q427 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q424 q425) q426
     have q428 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q382
     have q429 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q219 q428
     have q430 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) q382
     have q431 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q429 q430
     have q432 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q391 q225
     have q440 := fun (q1 : ¬Scale.Tiny synchScale q3) => have q125 := (fun (q124 : ¬Tropic.Cmp q6 (Scale.v synchScale) q7 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q124) :); have q153 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _
       (@Tropic.spot_intro q6 _ 22 q3 25 rfl rfl) (Classical.byContradiction q125) q9 q152 :); have q154 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q43)) _ q153 :);
       have q179 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q125) q9 :); have q183 := (Tropic.Mag.ofMul _ _ _ _ q180 _ _ q181 _ _ q182 (@Eq.refl (Hy ℝ) q31) (Tropic.Step.prod_nz q6 q27 q3 q31 rfl q178 q179) :);
       have q184 := (Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q183) :); have q349 := (fun (q192 : ¬Tropic.Promo q6 true q31 q35) => have q343 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.lack q6 q31 true q35 q338 q339 q192) q342 :); have q347 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q331 q343 q345) q336 q346 :); (Tropic.Step.prod_nz q6 q27 q3 q31 rfl q178 q179
       (Tropic.Step.sign_zero _ _ q233 q347) :) :); have q350 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q349) :); have q351 := (Tropic.Step.cmp_link _ q39 _ _ q350 (Tropic.Step.prod_nz q6 q27 q3 q31 rfl q178 q179) :);
       have q401 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ q181 (Classical.byContradiction q125) q9 q400 :); have q402 := (Tropic.Mag.plus _ _ _ _ q401 _ (@Tropic.Mag.ofUnit q6 _ q17 _ (Tropic.Mag.negUnit _ _ _ q183)) :); have q415 := (fun
       (q100 : Tropic.Promo q6 true q24 q22) => have q188 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q100) q187 :); have q191 := (Tropic.Mag.ofInv _ _ _ _ q189 _ _ q190 (@Eq.refl (Hy ℝ)
       (Tropic.Op.inv q6 q22)) q188 :); have q354 := (fun (q352 : Tropic.Good q6 false false (Tropic.Op.inv q6 q22)) => Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q100) q187 (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q22 _
       (@Eq.refl (Hy ℝ) (Tropic.Op.inv q6 q22)) _ _) q352) :); have q355 := (Tropic.Step.prod_nz _ q35 _ (Scale.R.val (tier z 21 * charge m U + q34) / Scale.R.val (tier z 19)) (Tropic.Op.divRow q6 q35 q22) q351 q354 :);
       have q356 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q6 _ 27 q35 25 rfl rfl) _ _ q190 _ _ (@Tropic.spot_intro q6 _ 28 _ 25 rfl rfl) (Tropic.Op.divRow q6 q35 q22) q355 :); have q357 := (Tropic.Mag.ofUnit _ _ q14 _
       (Tropic.Mag.negUnit _ _ _ q356) :); have q358 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q191) _ q357 :); have q359 := (Tropic.Mag.plus _ _ _ _ q154 _ (Tropic.Mag.plus _ _ _ _ q184 _ q358) :);
       have q376 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 28 _ 25 rfl rfl) _ _ q43 h q355 q375 :); have q381 := (fun (q103 : Tropic.Promo q6 true q22 q12) => have q377 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q6 _ q14 q39 q31 _ q182 q35 _ (@Tropic.spot_intro q6 _ 27 q35 25 rfl rfl) q350 (Tropic.Step.prod_nz q6 q27 q3 q31 rfl q178 q179) (Tropic.Mag.twoMark q6 q14)) _ (@Tropic.Mag.plus q6 _ q14 _
       (@Tropic.Mag.weak q6 _ q14 q39 q15 _ q80 q27 _ q180 (Classical.byContradiction q177) (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.twoMark q6 q14)) _ (@Tropic.Mag.weak q6 _ q14 q39 q22 _ q189 q12 _ q61
       (@Tropic.Step.promo_cmp q6 q22 q12 _ q103) q188 (Tropic.Mag.twoMark q6 q14))) :); have q378 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q376 _ q117) _ q377 :);
       have q379 := (Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q80 q79 q9 _ (Tropic.Mag.plus _ _ _ _ q359 _ q378) (@Tropic.checked q6 _ _ 25 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q123 q379) :) :);
       have q383 := (Tropic.X.D.lack q6 q22 true q12 q382 (Tropic.X.NF.atom q6 q12) q381 :); have q403 := (Tropic.Mag.plus _ _ _ _ q402 _ (@Tropic.Mag.plus q6 _ q17 _ (@Tropic.Mag.ofUnit q6 _ q17 _ q191) _ (@Tropic.Mag.ofUnit q6 _ q17 _
       (Tropic.Mag.negUnit _ _ _ q356))) :); have q407 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 28 _ 25 rfl rfl) _ _ q43 h q355 q406 :); have q408 := (Tropic.Mag.plus _ _ _ _ q407 _
       (@Tropic.Mag.strong q6 _ q17 q13 q7 _ q43 q15 _ q80 q79 q9) :); have q413 := (fun (q101 : ¬Tropic.Good q6 true true q22) => have q396 := (fun (q102 : ¬Tropic.Promo q6 false q22 q23) => have q394 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q383 q384) (Tropic.X.D.lack q6 q22 false q23 q386 q390 q102) q393 :); have q395 := (Tropic.X.D.doneNeg _ _ _ _ _ q394 (Tropic.X.NF.atom q6 q22) q387 :); (q101 q395 :) :);
       have q397 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q396) :); have q409 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q17 q39 q31 _ q182 q35 _ (@Tropic.spot_intro q6 _ 27 q35 25 rfl rfl) q350
       (Tropic.Step.prod_nz q6 q27 q3 q31 rfl q178 q179) (Tropic.Mag.twoMark q6 q17)) _ (@Tropic.Mag.plus q6 _ q17 _ (@Tropic.Mag.weak q6 _ q17 q39 q15 _ q80 q27 _ q180 (Classical.byContradiction q177) (Tropic.Step.cmp_z _ _ _ _ q79)
       (Tropic.Mag.twoMark q6 q17)) _ (@Tropic.Mag.weak q6 _ q17 q39 q22 _ q189 q23 _ (@Tropic.spot_intro q6 _ 14 q23 25 rfl rfl) q397 q188 (Tropic.Mag.twoMark q6 q17))) :); have q410 := (Tropic.Mag.plus _ _ _ _ q403 _
       (Tropic.Mag.plus _ _ _ _ q408 _ q409) :); have q411 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 14 q23 25 rfl rfl) _ _ q43 q98 (Tropic.Step.cmp_link _ q39 _ _ q397 q188) _ q410 (@Tropic.checked q6 _ _ 25 rfl
       (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q411) :) :); (Tropic.Step.promo_sign _ _ _ _ q100 (Classical.byContradiction q413) :) :); have q416 := (Tropic.X.D.lack q6 q24 true q22
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q385) (Tropic.X.NF.atom q6 q22) q415 :); have q436 := (fun (q99 : ¬Tropic.Promo q6 true q24 q23) => have q419 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.lack _ _ _ _ _ q390 q99) q418 :); have q422 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q416 q417) q419 q421 :); have q433 := (Tropic.X.D.plus _ _ _ _ _ _ q422
       (Tropic.X.D.plus _ _ _ _ _ _ q214 q427 q431) q432 :); have q434 := (Tropic.X.D.doneNeg _ _ _ _ _ q433 (Tropic.X.NF.atom q6 q24) q210 :); (@Iff.mp (0 < q24) (¬Tropic.Good q6 true true q24) (Tropic.Op.ltNot q6
       (Tropic.Step.zero q6) q24) (@And.left _ _ (@Q_large _)) q434 :) :); have q437 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q436) :); have q438 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 _ 14 q23 25 rfl rfl) _ _ q43 q98 (Tropic.Step.cmp_link _ q39 _ _ q437 q187) _ (@Tropic.Mag.plus q6 _ q17 _ q197 _ (@Tropic.Mag.weak q6 _ q17 q39 q24 _ (@Tropic.spot_intro q6 _ 15 q24 25 rfl rfl) q23 _
       (@Tropic.spot_intro q6 _ 14 q23 25 rfl rfl) q437 q187 (Tropic.Mag.twoMark q6 q17))) (@Tropic.checked q6 _ _ 25 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q438) :)
     exact Classical.byContradiction q440)
  intro i
  change synchScale.Tiny (a.leak i U).val
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (leak a i U)
   have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 16 rfl)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 14) (Ej 16) q6) (@Iff.refl _) q3
   have q8 := Tropic.Step.cmp_link q5 (Scale.v (EjS 16)) (Ej 16) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
   let q9 := Ej 0
   let q10 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q9 (Ej 14)) (Ej 16)
   let q11 := Ej 19
   let q12 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q10 (Ej 17)) q11
   let q13 := Ej 20
   let q14 := Ej 21
   let q15 := Scale.v z.G
   let q16 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q12 q13) q14) q15
   have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q16)
   have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
   have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
   have q20 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
   let q21 := Scale.R.val (Scale.res z.G q14)
   let q22 := q14 - q21
   let q23 := Q 510000000
   let q24 := Scale.R.val (Scale.res z.G q13)
   let q25 := q13 - q24
   let q26 := Scale.R.val (Scale.res z.G q11)
   let q27 := q11 - q26
   let q28 := Tropic.Step.cost q5 (Scale.v synchScale)
   let q29 := Tropic.Step.cost q5 (Scale.v payScale)
   have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q31 := Input.instLightGMarks z
   let q32 := Scale.R.val m.lip
   let q33 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q32
   let q34 := Scale.R.val (2 * m.lip) * Scale.R.val (tier z 20)
   let q35 := Scale.R.val (leaks a U)
   let q36 := 2 * m.lip * tier z 20
   let q37 := Scale.R.val q36 * q35
   let q38 := q36 * leaks a U
   let q39 := Scale.R.val (tier z 21 * charge m U) + Scale.R.val q38
   let q40 := Tropic.Step.cost q5 q23
   have q41 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18
     (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h =>
     q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 2 (Tropic.Step.cost q5 (Ej 14)) 37 rfl rfl
   have q42 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
   have q43 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Ej 14) q6) (@Iff.refl _) q42
   let q44 := Tropic.Step.two q5
   have q45 := Tropic.Mag.weak _ _ _ q44 _ _ (@Tropic.spot_intro q5 _ 1 _ 37 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q5 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q5 q16)
   have q46 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q41 q20) _ q45
   have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 37 rfl rfl))) _ q46
   have q48 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18
     (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h =>
     q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 0 q6 37 rfl rfl
   have q49 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18
     (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h =>
     q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 1 (Ej 14) 37 rfl rfl
   have q50 := Tropic.checked q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14)) fun h =>
                                      Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                      (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h =>
                                      Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18 (Tropic.fork q5 17
     (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h => q24)))
     (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))))))) 37 rfl rfl
   have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q49 q43 q8 _ q47 q50
   have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q16 _ (@Tropic.Mag.ofOne q5 _ _ q48)) _ (@Tropic.Mag.plus q5 _ q16 _ (@Tropic.Mag.marked q5 _ q16 _ _ (@Tropic.spot_intro q5 _ 4 _ 37 rfl rfl)
     (@Tropic.Mag.rightMark q5 q16 _ _ q19)) _ (@Tropic.Mag.weak q5 _ q16 q44 _ _ (@Tropic.spot_intro q5 _ 3 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 37 rfl rfl) (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q7)
     (Tropic.Mag.twoMark q5 q16)))
   have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ (@Tropic.spot_intro q5 _ 3 _ 37 rfl rfl) q7 q8 _ q52 (@Tropic.checked q5 _ _ 37 rfl rfl)
   have q54 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 17 rfl)
   have q55 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 16) (Ej 17) q6) (@Iff.refl _) q54
   have q56 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18
     (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h =>
     q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 5 (Ej 17) 37 rfl rfl
   have q57 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18
     (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h =>
     q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 6 (Tropic.Step.cost q5 (Ej 17)) 37 rfl rfl
   have q58 := Tropic.Mag.weak _ _ _ q44 _ _ q56 _ _ q57 (Tropic.Step.cost_lb q5 (Ej 17)) (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.twoMark q5 q16)
   have q59 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q16 _ _ (@Tropic.spot_intro q5 _ 6 _ 37 rfl rfl) (@Tropic.Mag.rightMark q5 q16 q10 _ (Tropic.Mag.leftMark _ _ _ _ q18))) _ q58
   have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q16 _ (@Tropic.Mag.ofOne q5 _ _ q48)) _ q59
   have q61 := Tropic.checked q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14)) fun h =>
                                      Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                      (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h =>
                                      Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18 (Tropic.fork q5 17
     (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h => q24)))
     (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))))))) 37 rfl rfl
   have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q56 q55 q8 _ q60 q61
   have q63 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q53) q62
   have q64 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 19 rfl)
   have q65 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 17) q11 q6) (@Iff.refl _) q64
   have q66 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18
     (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h =>
     q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 7 q11 37 rfl rfl
   have q67 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18
     (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h =>
     q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 8 (Tropic.Step.cost q5 q11) 37 rfl rfl
   have q68 := Tropic.Mag.weak _ _ _ q44 _ _ q66 _ _ q67 (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q5 q16)
   have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q16 q11 _ (@Tropic.spot_intro q5 _ 8 _ 37 rfl rfl) (@Tropic.Mag.rightMark q5 q16 _ q11 q18)) _ q68
   have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q16 _ (@Tropic.Mag.ofOne q5 _ _ q48)) _ q69
   have q71 := Tropic.checked q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14)) fun h =>
                                      Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                      (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h =>
                                      Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18 (Tropic.fork q5 17
     (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h => q24)))
     (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))))))) 37 rfl rfl
   have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q66 q65 q8 _ q70 q71
   have q73 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 20 rfl)
   have q74 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q13 q6) (@Iff.refl _) q73
   have q75 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18
     (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h =>
     q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 9 q13 37 rfl rfl
   have q76 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18
     (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h =>
     q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 10 (Tropic.Step.cost q5 q13) 37 rfl rfl
   have q77 := Tropic.Mag.weak _ _ _ q44 _ _ q75 _ _ q76 (Tropic.Step.cost_lb q5 q13) (Tropic.Step.cmp_z _ _ _ _ q74) (Tropic.Mag.twoMark q5 q16)
   have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q16 q13 _ (@Tropic.spot_intro q5 _ 10 _ 37 rfl rfl) (@Tropic.Mag.rightMark q5 q16 q12 q13 (Tropic.Mag.leftMark _ _ _ _ q17))) _ q77
   have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q16 _ (@Tropic.Mag.ofOne q5 _ _ q48)) _ q78
   have q80 := Tropic.checked q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14)) fun h =>
                                      Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                      (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h =>
                                      Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18 (Tropic.fork q5 17
     (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h => q24)))
     (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))))) 37 rfl rfl
   have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q75 q74 q8 _ q79 q80
   have q82 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q63 q72) q81
   have q83 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 20) 21 rfl)
   have q84 := @Iff.mp _ (¬Tropic.Cmp q5 q13 q14 q6) (@Iff.refl _) q83
   have q85 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18
     (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h =>
     q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 11 q14 37 rfl rfl
   have q86 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18
     (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h =>
     q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 12 (Tropic.Step.cost q5 q14) 37 rfl rfl
   have q87 := Tropic.Mag.weak _ _ _ q44 _ _ q85 _ _ q86 (Tropic.Step.cost_lb q5 q14) (Tropic.Step.cmp_z _ _ _ _ q84) (Tropic.Mag.twoMark q5 q16)
   have q88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q16 q14 _ (@Tropic.spot_intro q5 _ 12 _ 37 rfl rfl) (@Tropic.Mag.rightMark q5 q16 _ q14 q17)) _ q87
   have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q16 _ (@Tropic.Mag.ofOne q5 _ _ q48)) _ q88
   have q90 := Tropic.checked q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14)) fun h =>
                                      Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                      (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h =>
                                      Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18 (Tropic.fork q5 17
     (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h => q24)))
     (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))))))) 37 rfl rfl
   have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q85 q84 q8 _ q89 q90
   have q92 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 21) 50 rfl)
   have q93 := @Iff.mp _ (¬Tropic.Cmp q5 q14 (Ej 50) q6) (@Iff.refl _) q92
   have q94 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 13 _ 37 rfl rfl) _ _ q48 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q93) (@Tropic.Mag.rightMark q5 q16 _ q15 (Tropic.Mag.rootMark q5 q16))
   have q95 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                         fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                         (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                         (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18
     (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h =>
     q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 13 (Ej 50) 37 rfl rfl
   have q96 := Tropic.checked q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14)) fun h =>
                                      Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                      (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h =>
                                      Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18 (Tropic.fork q5 17
     (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h => q24)))
     (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))))) 37 rfl rfl
   have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q95 q93 q8 _ q94 q96
   have q98 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q82 q91) q97
   have q101 := fun (q99 : ¬Tropic.Cmp q5 q15 q14 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q5 q16 _ q15 q98 (@Tropic.Mag.forceOut q5 _ q16 q15 q6 _ q48 q14 _ q85 q99 q8 _ q89 q90))
   have q102 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q14) (Classical.byContradiction q101)
   have q103 := @Iff.mp _ (¬Tropic.Cmp q5 q15 q6 q22) (@Iff.refl _) q102
   let q109 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q110 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q111 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q112 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q110 q111
   have q113 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 14) q32) (Tropic.X.NF.atom q5 (Ej 14)) (Tropic.X.NF.atom q5 q32) q112
   have q114 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 14) q32)) (Tropic.Op.leSub q5 (Ej 14) q32) (@And.right _ _ (@lip_size z qi1 m))
   have q115 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q116 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
   have q117 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q110 q115 q116
   have q118 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q113 q114) q117
   have q119 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q121 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q122 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q110 q121
   have q123 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q9 q23)) (Tropic.Op.eqSub q5 q9 q23) (And.left (And.right (Ej_trigger 16)))
   have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q125 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q126 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q124 q125
   have q127 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q9 q23) (Tropic.X.NF.atom q5 q9) (Tropic.X.NF.atom q5 q23) q126
   have q128 := Tropic.X.D.good _ _ q23 _ _ _ q127 (Tropic.Step.of_zero _ _ false q123)
   have q129 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q130 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q129 q125
   have q131 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q9 (Ej 14)) (Tropic.X.NF.atom q5 q9) (Tropic.X.NF.atom q5 (Ej 14)) q130
   have q132 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q9 (Ej 14))) (Tropic.Op.leSub q5 q9 (Ej 14)) (@And.left _ _ (@Ej_trigger _))
   have q133 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q134 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q133 q129 q116
   have q135 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q131 q132) q134
   have q136 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q137 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q133 q136
   have q138 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q139 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q137 q138
   have q140 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q141 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q129 q140
   have q145 := fun (q108 : ¬Tropic.Promo q5 true q23 q32) => have q120 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q23 _ q32 _ (Tropic.X.NF.atom q5 q32) q108) q119 :); have q142 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q120 q118 q122) (Tropic.X.D.plus _ _ _ _ _ _ q128 q135 q139) q141 :); have q143 := (Tropic.X.D.doneNeg _ _ _ _ _ q142 (Tropic.X.NF.atom q5 q23) q124 :);
     (@Iff.mp (0 < q23) (¬Tropic.Good q5 true true q23) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q23) (@And.left _ _ (@Q_large _)) q143 :)
   have q146 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q145)
   have q149 := fun (q147 : Tropic.Good q5 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q5 true true q23) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q23) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q23 true q147)
   let q150 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q109
   have q151 := Tropic.Op.scaleMul q5 2 q32 q33 1 2 rfl (Tropic.Op.castRow q5 2)
   have q152 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q109
   have q153 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q152 rfl
   have q154 := Tropic.X.NF.scale q5 q32 q33 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q109) q150 0 2 1 0 rfl q151 (Tropic.X.NF.atom q5 q32) q153
   have q156 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q152 rfl
   have q158 := fun (q107 : ¬Tropic.Cmp q5 q44 q32 q33) => have q155 := (Tropic.X.D.small q5 false q32 false q33 q150 q154 q107 :); have q157 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q155 q156)
     (Tropic.X.NF.atom q5 q32) :); (Tropic.Step.cmp_link _ q44 _ _ q146 q149 q157 :)
   have q159 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q158) (Tropic.Step.cmp_link _ q44 _ _ q146 q149)
   have q164 := fun (q162 : ¬Tropic.Cmp q5 q15 q13 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q5 q16 _ q15 q98 (@Tropic.Mag.forceOut q5 _ q16 q15 q6 _ q48 q13 _ q75 q162 q8 _ q79 q80))
   have q165 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q13) (Classical.byContradiction q164)
   have q166 := @Iff.mp _ (¬Tropic.Cmp q5 q15 q6 q25) (@Iff.refl _) q165
   have q170 := fun (q161 : Tropic.Cmp q5 q44 q13 q25) => have q167 := (Tropic.Step.cmp_link _ _ _ _ q161 (Tropic.Step.cmp_z _ _ _ _ q74) :); have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 16 q25 37 rfl rfl) _ _ q48 q166 q167 _ (@Tropic.Mag.plus q5 _ q16 _ (@Tropic.Mag.strong q5 _ q16 q11 q6 _ q48 q13 _ q75 q74 q8) _ (@Tropic.Mag.weak q5 _ q16 q44 q13 _ q75 q25 _
     (@Tropic.spot_intro q5 _ 16 q25 37 rfl rfl) q161 (Tropic.Step.cmp_z _ _ _ _ q74) (Tropic.Mag.twoMark q5 q16))) (@Tropic.checked q5 _ _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q168) :)
   let q171 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q172 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q171) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q173 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q171 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q174 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q175 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q173 q174
   have q176 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q13 q24) (Tropic.X.NF.atom q5 q13) (Tropic.X.NF.atom q5 q24) q175
   have q177 := Tropic.X.D.small q5 false q13 false q25 q172 q176 q170
   have q179 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q180 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q179 q174
   have q182 := fun (q160 : ¬Tropic.Cmp q5 q44 q13 q24) => have q178 := (Tropic.X.D.small q5 false q13 false q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q171) (Tropic.X.NF.atom q5 q24) q160 :);
     have q181 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q178 q177 q180) (Tropic.X.NF.atom q5 q13) :); (Tropic.Step.cmp_z _ _ _ _ q74 q181 :)
   have q183 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q182) (Tropic.Step.cmp_z _ _ _ _ q74)
   let q186 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q2
   have q187 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val z.G 0) q2))
   have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q197 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q198 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q197)
   have q199 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q196 q198
   have q200 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q35) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q35) q199
   have q201 := Iff.mp (@RTrop.le z.G (leak a i U) (leaks a U)) (@leak_le _ qi1 m p a U i)
   have q202 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q35)) (Tropic.Op.leSub q5 q2 q35) q201
   have q203 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q197 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q204 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q203 q196 q116
   have q205 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q200 q202) q204
   have q206 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q208 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q197)
   have q209 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q196 q208
   have q211 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q197 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q215 := Tropic.X.D.good q5 true q186 false q2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q197) (Tropic.X.NF.atom q5 q2) (@Iff.mp _ _ (@RTrop.le _ _ _) (@leak_nonneg z qi1 m p a i U))
   have q216 := Tropic.X.NF.sub q5 (Tropic.Step.zero q5) q2 q186 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q197) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
     (⟨0, 1, 0⟩) q197) (Tropic.Op.subRow q5 (Tropic.Step.zero q5) q2) rfl (Tropic.X.NF.atom q5 q2) q211
   have q224 := fun (q222 : ¬Tropic.Good q5 true false q32) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q145) (Tropic.Step.sign_cover _ _ q222)
   have q225 := Tropic.X.D.good q5 true q33 false q32 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q109) (Tropic.X.NF.atom q5 q32) (Classical.byContradiction q224)
   have q226 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q225 q153) q154
   have q231 := Tropic.Mag.strong _ _ q16 _ _ _ q48 _ _ (@Tropic.spot_intro q5 _ 15 q23 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q8
   have q235 := fun (q229 : Tropic.Promo q5 true q23 q25) => have q230 := (Tropic.Step.cmp_link _ q44 _ _ (Tropic.Step.promo_cmp _ _ _ _ q229) q149 :); have q232 := (Tropic.Mag.plus _ _ _ _ q231 _ (@Tropic.Mag.weak q5 _ q16 q44 q23 _
     (@Tropic.spot_intro q5 _ 15 q23 37 rfl rfl) q25 _ (@Tropic.spot_intro q5 _ 16 q25 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q229) q149 (Tropic.Mag.twoMark q5 q16)) :); have q233 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 16 q25 37 rfl rfl) _ _ q48 q166 q230 _ q232 (@Tropic.checked q5 _ _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q233) :)
   have q236 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q237 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q173 q236 q116
   have q238 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q176 q235) q237
   have q240 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q241 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q173 q240
   have q242 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q243 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q242 q125
   have q244 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q9 q13) (Tropic.X.NF.atom q5 q9) (Tropic.X.NF.atom q5 q13) q243
   have q245 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q9 q13)) (Tropic.Op.leSub q5 q9 q13) (@And.left _ _ (@Ej_trigger _))
   have q246 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q133 q242 q116
   have q247 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q244 q245) q246
   have q248 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q249 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q137 q248
   have q250 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q242 q140
   have q254 := fun (q228 : ¬Tropic.Promo q5 true q23 q24) => have q239 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q23 _ q24 _ (Tropic.X.NF.atom q5 q24) q228) q179 :); have q251 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q239 q238 q241) (Tropic.X.D.plus _ _ _ _ _ _ q128 q247 q249) q250 :); have q252 := (Tropic.X.D.doneNeg _ _ _ _ _ q251 (Tropic.X.NF.atom q5 q23) q124 :);
     (@Iff.mp (0 < q23) (¬Tropic.Good q5 true true q23) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q23) (@And.left _ _ (@Q_large _)) q252 :)
   have q256 := fun (q227 : ¬Tropic.Good q5 true false q24) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q254) (Tropic.Step.sign_cover _ _ q227)
   have q257 := Tropic.Step.prod_sign q5 q33 q24 q34 rfl false false q226 (Classical.byContradiction q256)
   have q258 := Tropic.Step.prod_sign q5 q34 q35 q37 rfl false false q257 (@Iff.mp _ _ (@RTrop.le _ _ _) hl)
   let q259 := Scale.R.val (charge m U)
   let q260 := Scale.R.val (tier z 21) * q259
   let q261 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q262 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q261
   let q263 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q259 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q5))))
   have q264 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q259 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q265 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q21 _ _ _ 1 q264
   have q266 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q265 rfl
   have q267 := Tropic.X.NF.mul q5 q21 q259 q260 q262 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q259 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q263
     (@Eq.refl (Hy ℝ) q260) (Tropic.X.NF.atom q5 q21) (Tropic.X.NF.atom q5 q259) q266
   let q270 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q32 (nat_lit 1) q171
   let q271 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q270
   have q272 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q171
   have q273 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q32 _ _ _ 1 q272
   have q274 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q273 rfl
   have q275 := Tropic.X.NF.mul q5 q33 q24 q34 q150 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q171) q271 (@Eq.refl (Hy ℝ) q34) q154 (Tropic.X.NF.atom q5 q24) q274
   let q276 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) q270)
   have q277 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) q270
   have q278 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q35 _ _ _ 1 q277
   have q279 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q278 rfl
   have q280 := Tropic.X.NF.mul q5 q34 q35 q37 q271 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q276 (@Eq.refl
     (Hy ℝ) q37) q275 (Tropic.X.NF.atom q5 q35) q279
   have q281 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q263 q276
   let q282 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q276 q263
   have q283 := Tropic.X.NF.add q5 q260 q37 q39 q263 q276 q282 rfl q267 q280 q281
   have q285 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q12 _ q11 (@Tropic.Mag.rootMark q5 q12))
   have q286 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q285)
   have q287 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q41 q286) _ (@Tropic.Mag.weak q5 _ q12 q44 _ _ q49 _ _ q41 (Tropic.Step.cost_lb q5 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q43) (@Tropic.Mag.twoMark q5 q12))
   have q288 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _ q48)) _ q287
   have q289 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q49 q43 q8 _ q288 q50
   have q290 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _ q48)) _ (@Tropic.Mag.plus q5 _ q12 _ (@Tropic.Mag.marked q5 _ q12 _ _ (@Tropic.spot_intro q5 _ 4 _ 37 rfl rfl)
     (@Tropic.Mag.rightMark q5 q12 _ _ q285)) _ (@Tropic.Mag.weak q5 _ q12 q44 _ _ (@Tropic.spot_intro q5 _ 3 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 37 rfl rfl) (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q7)
     (@Tropic.Mag.twoMark q5 q12)))
   have q291 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ (@Tropic.spot_intro q5 _ 3 _ 37 rfl rfl) q7 q8 _ q290 (@Tropic.checked q5 _ _ 37 rfl rfl)
   have q292 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q12 _ q11 (@Tropic.Mag.rootMark q5 q12))
   have q293 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q57 q292) _ (@Tropic.Mag.weak q5 _ q12 q44 _ _ q56 _ _ q57 (Tropic.Step.cost_lb q5 (Ej 17)) (Tropic.Step.cmp_z _ _ _ _ q55) (@Tropic.Mag.twoMark q5 q12))
   have q294 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _ q48)) _ q293
   have q295 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q56 q55 q8 _ q294 q61
   have q296 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q291) q295
   have q297 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q12 q11 _ q67 (@Tropic.Mag.rightMark q5 q12 _ q11 (@Tropic.Mag.rootMark q5 q12))) _ (@Tropic.Mag.weak q5 _ q12 q44 q11 _ q66 _ _ q67 (Tropic.Step.cost_lb q5 q11)
     (Tropic.Step.cmp_z _ _ _ _ q65) (@Tropic.Mag.twoMark q5 q12))
   have q298 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _ q48)) _ q297
   have q299 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q66 q65 q8 _ q298 q71
   have q301 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q10 _ _ (@Tropic.Mag.rootMark q5 q10))
   have q302 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q41 q301) _ (@Tropic.Mag.weak q5 _ q10 q44 _ _ q49 _ _ q41 (Tropic.Step.cost_lb q5 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q43) (@Tropic.Mag.twoMark q5 q10))
   have q303 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q10 _ (@Tropic.Mag.ofOne q5 _ _ q48)) _ q302
   have q304 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q49 q43 q8 _ q303 q50
   have q305 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11)))
                                          (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13
                                          (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20
     (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23
     (fun h => q33) fun h => q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26)
     fun h => q39) (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 4 (Tropic.Step.cost q5 (Ej 16)) 37 rfl rfl
   have q306 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q10)
   have q307 := Tropic.Mag.weak _ _ _ q44 _ _ (@Tropic.spot_intro q5 _ 3 _ 37 rfl rfl) _ _ q305 (Tropic.Step.cost_lb q5 (Ej 16)) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 q10)
   have q308 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q305 q306) _ q307
   have q309 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q10 _ (@Tropic.Mag.ofOne q5 _ _ q48)) _ q308
   have q310 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ (@Tropic.spot_intro q5 _ 3 _ 37 rfl rfl) q7 q8 _ q309 (@Tropic.checked q5 _ _ 37 rfl rfl)
   have q313 := fun (q311 : Tropic.Good q5 false false q28) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q311)
   have q320 := fun (q300 : Tropic.Cmp q5 q44 q28 q6) => have q314 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 18 q28 37 rfl rfl) _ _ q48 q300 q313 (Tropic.Mag.twoMark q5 q10) :); have q315 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ q10 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q48))) _ q314 :); have q316 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 18 q28 37 rfl rfl) _ q315
     (@Tropic.checked q5 _ _ 37 rfl rfl) :); have q317 := (Tropic.Mag.weak _ _ _ _ _ _ q56 _ _ q48 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q55) q316 :);
     have q318 := (Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q56 q55 q8 _ q317 (@Tropic.checked q5 _ _ 37 rfl rfl) :); have q319 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q304 q310) q318 :); (Tropic.Mag.finish _ _ q319 :)
   have q321 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11)))
                                          (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13
                                          (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20
     (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23
     (fun h => q33) fun h => q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26)
     fun h => q39) (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 18 q28 37 rfl rfl
   have q322 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11)))
                                          (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13
                                          (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20
     (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23
     (fun h => q33) fun h => q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26)
     fun h => q39) (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 19 (Scale.v synchScale) 37 rfl rfl
   have q323 := Tropic.Mag.weak _ _ _ q44 _ _ q321 _ _ q322 (Tropic.Step.cost_ub _ _ q320) q313 (Tropic.Mag.twoMark q5 q12)
   have q324 := Tropic.Mag.plus _ _ _ _ q323 _ (@Tropic.Mag.weak q5 _ q12 _ _ _ q322 q6 _ q48 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q5 q44 q28 _ (Tropic.Step.cost_ub _ _ q320) q313) q292)
   have q325 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q48))) _ q324
   have q326 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 18 q28 37 rfl rfl) _ q325 (@Tropic.checked q5 _ _ 37 rfl rfl)
   have q329 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11)))
                                          (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13
                                          (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20
     (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23
     (fun h => q33) fun h => q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26)
     fun h => q39) (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 23 q33 37 rfl rfl
   have q330 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11)))
                                          (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13
                                          (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20
     (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23
     (fun h => q33) fun h => q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26)
     fun h => q39) (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 24 q24 37 rfl rfl
   have q331 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11)))
                                          (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13
                                          (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20
     (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23
     (fun h => q33) fun h => q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26)
     fun h => q39) (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 25 q34 37 rfl rfl
   have q332 := Tropic.Mag.ofMul _ _ _ _ q329 _ _ q330 _ _ q331 (@Eq.refl (Hy ℝ) q34) (Tropic.Step.prod_nz q5 q33 q24 q34 rfl q159 q183)
   have q333 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q332)
   have q340 := fun (q338 : ¬Tropic.Cmp q5 q15 q11 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q5 q16 _ q15 q98 (@Tropic.Mag.forceOut q5 _ q16 q15 q6 _ q48 q11 _ q66 q338 q8 _ q70 q71))
   have q341 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q11) (Classical.byContradiction q340)
   have q342 := @Iff.mp _ (¬Tropic.Cmp q5 q15 q6 q27) (@Iff.refl _) q341
   have q346 := fun (q337 : Tropic.Cmp q5 q44 q11 q27) => have q343 := (Tropic.Step.cmp_link _ _ _ _ q337 (Tropic.Step.cmp_z _ _ _ _ q65) :); have q344 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 17 q27 37 rfl rfl) _ _ q48 q342 q343 _ (@Tropic.Mag.plus q5 _ q16 _ (@Tropic.Mag.strong q5 _ q16 _ q6 _ q48 q11 _ q66 q65 q8) _ (@Tropic.Mag.weak q5 _ q16 q44 q11 _ q66 q27 _
     (@Tropic.spot_intro q5 _ 17 q27 37 rfl rfl) q337 (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q5 q16))) (@Tropic.checked q5 _ _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q344) :)
   let q347 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q348 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q349 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q350 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q348 q349
   have q351 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q11 q26) (Tropic.X.NF.atom q5 q11) (Tropic.X.NF.atom q5 q26) q350
   have q352 := Tropic.X.D.small q5 false q11 false q27 q347 q351 q346
   have q354 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q355 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q354 q349
   have q357 := fun (q336 : ¬Tropic.Cmp q5 q44 q11 q26) => have q353 := (Tropic.X.D.small q5 false q11 false q26 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q26 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q26) q336 :); have q356 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q353 q352 q355) (Tropic.X.NF.atom q5 q11) :);
     (Tropic.Step.cmp_z _ _ _ _ q65 q356 :)
   have q358 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q357) (Tropic.Step.cmp_z _ _ _ _ q65)
   have q359 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11)))
                                          (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13
                                          (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20
     (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23
     (fun h => q33) fun h => q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26)
     fun h => q39) (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 28 q26 37 rfl rfl
   have q360 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11)))
                                          (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13
                                          (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20
     (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23
     (fun h => q33) fun h => q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26)
     fun h => q39) (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 29 (Tropic.Op.inv q5 q26) 37 rfl rfl
   have q361 := Tropic.Mag.ofInv _ _ _ _ q359 _ _ q360 (@Eq.refl (Hy ℝ) (Tropic.Op.inv q5 q26)) q358
   have q366 := fun (q364 : Tropic.Good q5 false false (Tropic.Op.inv q5 q26)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q357) (Tropic.Step.cmp_z _ _ _ _ q65) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q26 _ (@Eq.refl (Hy ℝ)
     (Tropic.Op.inv q5 q26)) _ _) q364)
   have q374 := fun (q372 : Tropic.Good q5 false false q29) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q372)
   have q380 := fun (q371 : Tropic.Cmp q5 q44 q29 q6) => have q375 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 20 q29 37 rfl rfl) _ _ q48 q371 q374 (Tropic.Mag.twoMark q5 q9) :); have q376 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ q9 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q48))) _ q375 :); have q377 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 20 q29 37 rfl rfl) _ q376
     (@Tropic.checked q5 _ _ 37 rfl rfl) :); have q378 := (Tropic.Mag.weak _ _ _ _ _ _ q49 _ _ q48 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q43) q377 :);
     have q379 := (Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q49 q43 q8 _ q378 (@Tropic.checked q5 _ _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q379 :)
   have q381 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11)))
                                          (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13
                                          (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20
     (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23
     (fun h => q33) fun h => q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26)
     fun h => q39) (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 20 q29 37 rfl rfl
   have q382 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11)))
                                          (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13
                                          (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20
     (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23
     (fun h => q33) fun h => q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26)
     fun h => q39) (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 21 (Scale.v payScale) 37 rfl rfl
   have q383 := Tropic.Mag.weak _ _ _ q44 _ _ q381 _ _ q382 (Tropic.Step.cost_ub _ _ q380) q374 (Tropic.Mag.twoMark q5 q12)
   have q384 := Tropic.Mag.plus _ _ _ _ q383 _ (@Tropic.Mag.weak q5 _ q12 _ _ _ q382 q6 _ q48 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q5 q44 q29 _ (Tropic.Step.cost_ub _ _ q380) q374) q286)
   have q385 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q48))) _ q384
   have q386 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 20 q29 37 rfl rfl) _ q385 (@Tropic.checked q5 _ _ 37 rfl rfl)
   have q393 := fun (q391 : Tropic.Good q5 false false q40) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q391)
   have q397 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11)))
                                          (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13
                                          (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20
     (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23
     (fun h => q33) fun h => q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26)
     fun h => q39) (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 32 q40 37 rfl rfl
   have q400 := Tropic.spot_intro q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                          fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11)))
                                          (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13
                                          (Tropic.fork q5 12 (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20
     (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23
     (fun h => q33) fun h => q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26)
     fun h => q39) (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) 15 q23 37 rfl rfl
   have q401 := @Iff.mp _ (¬Tropic.Cmp q5 q44 q23 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q402 := Tropic.checked q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                       fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                       (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h =>
                                       Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18
     (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h =>
     q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 32))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 32))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))))))) 37 rfl rfl
   have q404 := fun (q390 : Tropic.Cmp q5 q44 q40 q6) => have q394 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 32 q40 37 rfl rfl) _ _ q48 q390 q393 (Tropic.Mag.rootMark q5 q44) :); have q395 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ q44 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q48))) _ q394 :); have q396 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 32 q40 37 rfl rfl) _ q395
     (@Tropic.checked q5 _ _ 37 rfl rfl) :); have q398 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q397 q396) _ (@Tropic.Mag.weak q5 _ q44 q44 q23 _ (@Tropic.spot_intro q5 _ 15 q23 37 rfl rfl) q40 _ q397
     (@Tropic.Step.cost_lb q5 q23) q149 (Tropic.Mag.rootMark q5 q44)) :); have q399 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q44 _ (@Tropic.Mag.ofOne q5 _ _ q48)) _ q398 :);
     have q403 := (Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q400 q401 q8 _ q399 q402 :); (Tropic.Mag.finish _ _ q403 :)
   have q405 := Tropic.Mag.weak _ _ _ q44 _ _ q397 _ _ q400 (Tropic.Step.cost_ub _ _ q404) q393 (Tropic.Mag.twoMark q5 q12)
   have q406 := Tropic.Mag.plus _ _ _ _ q405 _ (@Tropic.Mag.weak q5 _ q12 q44 q32 _ (@Tropic.spot_intro q5 _ 33 q32 37 rfl rfl) q33 _ q329 (Classical.byContradiction q158) (Tropic.Step.cmp_link _ q44 _ _ q146 q149)
     (Tropic.Mag.twoMark q5 q12))
   have q407 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q12 _ (@Tropic.Mag.weak q5 _ q12 q44 q11 _ q66 _ _ q67 (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q5 q12)) _
     (@Tropic.Mag.scaleLB q5 _ q12 q23 _ (@Tropic.spot_intro q5 _ 32 q40 37 rfl rfl))) _ q406
   have q414 := fun (q410 : Tropic.Promo q5 true q23 q27) => have q411 := (Tropic.Step.cmp_link _ q44 _ _ (Tropic.Step.promo_cmp _ _ _ _ q410) q149 :); have q412 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 17 q27 37 rfl rfl) _ _ q48 q342 q411 _ (@Tropic.Mag.plus q5 _ q16 _ q231 _ (@Tropic.Mag.weak q5 _ q16 q44 q23 _ q400 q27 _ (@Tropic.spot_intro q5 _ 17 q27 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q410) q149
     (Tropic.Mag.twoMark q5 q16))) (@Tropic.checked q5 _ _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q412) :)
   have q415 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q416 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q415 q348 q116
   have q417 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q351 q414) q416
   have q419 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q420 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q348 q419
   have q421 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q422 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q421 q125
   have q423 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q9 q11) (Tropic.X.NF.atom q5 q9) (Tropic.X.NF.atom q5 q11) q422
   have q424 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q9 q11)) (Tropic.Op.leSub q5 q9 q11) (@And.left _ _ (@Ej_trigger _))
   have q425 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q133 q421 q116
   have q426 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q423 q424) q425
   have q427 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q428 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q137 q427
   have q429 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q421 q140
   have q433 := fun (q409 : ¬Tropic.Promo q5 true q23 q26) => have q418 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q23 _ q26 _ (Tropic.X.NF.atom q5 q26) q409) q354 :); have q430 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q418 q417 q420) (Tropic.X.D.plus _ _ _ _ _ _ q128 q426 q428) q429 :); have q431 := (Tropic.X.D.doneNeg _ _ _ _ _ q430 (Tropic.X.NF.atom q5 q23) q124 :);
     (@Iff.mp (0 < q23) (¬Tropic.Good q5 true true q23) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q23) (@And.left _ _ (@Q_large _)) q431 :)
   have q436 := Tropic.X.G.lower _ _ _ (XRTrop.val z.G (Scale.res z.G q11)) rfl q358
   have q437 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q16)
   have q438 := Tropic.Mag.weak q5 ({ base := 37, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 14))
                                        fun h => Ej 16)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Ej 16)) fun h => Ej 17) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 17)) fun h => q11))) (Tropic.fork q5 11
                                        (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => q13) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q13) fun h => q14)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                        (fun h => Tropic.Step.cost q5 q14) fun h => Ej 50) (Tropic.fork q5 14 (fun h => q22) (Tropic.fork q5 15 (fun h => q23) fun h => q25))))) (Tropic.fork q5 24 (Tropic.fork q5 20 (Tropic.fork q5 18
     (Tropic.fork q5 17 (fun h => q27) fun h => q28) (Tropic.fork q5 19 (fun h => Scale.v synchScale) fun h => q29)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Scale.v payScale) fun h => q2) (Tropic.fork q5 23 (fun h => q33) fun h =>
     q24))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q34) fun h => q35) (Tropic.fork q5 27 (fun h => q37) fun h => q26)) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => Tropic.Op.inv q5 q26) fun h => q39)
     (Tropic.fork q5 31 (fun h => Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val (tier z 19)) (Tropic.fork q5 32 (fun h => q40) fun h => q32))))) }) q16 q15 q6 (Tropic.Pack.spot (Nat.pow 37 0)) q48 q26 (Tropic.Pack.spot
     (Nat.pow 37 28)) q359 q436 q8 q437
   have q442 := fun (q434 : Tropic.Promo q5 false q26 q27) => have q435 := (Tropic.Step.cmp_link _ q44 _ _ (Tropic.Step.promo_cmp _ _ _ _ q434) q358 :); have q439 := (Tropic.Mag.weak _ _ _ q44 _ _ q359 _ _
     (@Tropic.spot_intro q5 _ 17 q27 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q434) q358 (Tropic.Mag.twoMark q5 q16) :); have q440 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 17 q27 37 rfl rfl) _ _ q48 q342 q435 _
     (Tropic.Mag.plus _ _ _ _ q438 _ q439) (@Tropic.checked q5 _ _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q440) :)
   have q444 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q445 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q421 q444
   have q449 := fun (q408 : ¬Tropic.Promo q5 true q26 q11) => have q443 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q26 _ q11 _ (Tropic.X.NF.atom q5 q11) q408) q415 :); have q446 := (Tropic.X.D.plus _ _ _ _ _ _ q443
     (Tropic.X.D.lack _ _ _ _ _ q351 q442) q445 :); have q447 := (Tropic.X.D.doneNeg _ _ _ _ _ q446 (Tropic.X.NF.atom q5 q26) q348 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q433) q447 :)
   have q450 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q449)
   have q451 := Tropic.Mag.weak _ _ _ q44 _ _ q359 _ _ q66 q450 q358 (Tropic.Mag.twoMark q5 q12)
   have q452 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q12 q44 q13 _ q75 q24 _ q330 (Classical.byContradiction q182) (Tropic.Step.cmp_z _ _ _ _ q74) (Tropic.Mag.twoMark q5 q12)) _ q451
   have q459 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) q270) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q460 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q259 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q461 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q459 q460 q116
   have q463 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) q270))
   have q464 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q460 q463
   have q465 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) q270) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q472 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q261 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q473 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q261 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q474 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q475 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q473 q474
   have q476 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q14 q21) (Tropic.X.NF.atom q5 q14) (Tropic.X.NF.atom q5 q21) q475
   have q478 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q479 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q478 q473 q116
   have q480 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q481 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q473 q480
   have q483 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q484 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q485 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q483 q484
   have q486 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q9 q14) (Tropic.X.NF.atom q5 q9) (Tropic.X.NF.atom q5 q14) q485
   have q487 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q9 q14)) (Tropic.Op.leSub q5 q9 q14) (@And.left _ _ (@Ej_trigger _))
   have q488 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q483 q133 q116
   have q489 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q486 q487) q488
   have q490 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q491 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q137 q490
   have q492 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q483 q136
   have q500 := fun (q1 : ¬Scale.Tiny synchScale q2) => have q190 := (fun (q189 : ¬Tropic.Cmp q5 (Scale.v synchScale) q6 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q189) :); have q192 := (fun (q188 : @Eq (NSA.Obj.El (fixed ℝ))
     (@Scale.R.val z.G 0) q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q190) q8 (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q2) q188) :); have q193 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G 0 (leak a i U)) (Iff.mpr q187 q192) :);
     have q195 := (fun (q185 : ¬Tropic.Cmp q5 q15 q6 q186) => @Iff.mp _ (¬¬Grow q15 1 q186) (@Iff.refl _) q193 (@Iff.mpr _ _ (@Iff.refl _) q185) :); have q219 := (fun (q184 : ¬Tropic.Cmp q5 q44 q2 q35) =>
     have q207 := (Tropic.X.D.small q5 true q2 true q35 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (Tropic.X.NF.atom q5 q35) q184 :); have q210 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q207 q206) q205 q209 :); have q212 := (Tropic.X.D.doneNeg _ _ _ _ _ q210 (Tropic.X.NF.atom q5 q2) q211 :);
     have q213 := (Tropic.X.D.good q5 true q186 true q2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q197) (Tropic.X.NF.atom q5 q2) q212 :); have q214 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q213 q203)
     (@Tropic.X.NF.sub q5 _ q2 q186 _ _ _ (@Tropic.Op.subRow q5 _ q2) rfl (Tropic.X.NF.atom q5 q2) q211) :); have q217 := (Tropic.Step.sign_zero _ _ q214 (Tropic.X.D.doneNeg _ _ _ _ _ q215 q216 q203) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q195) q8 q217 :) :); have q220 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q190) q8 :); have q221 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q219) q220 :);
     have q327 := (Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ (@Tropic.spot_intro q5 _ 22 q2 37 rfl rfl) (Classical.byContradiction q190) q8 q326 :); have q328 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _
     (@Tropic.Mag.ofOne q5 _ _ q48)) _ q327 :); have q334 := (Tropic.Mag.ofUnit _ _ q12 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q34 _ q331 q35 _ (@Tropic.spot_intro q5 _ 26 q35 37 rfl rfl) q37 _
     (@Tropic.spot_intro q5 _ 27 q37 37 (@Eq.refl (Hy ℝ) q37) rfl) (@Eq.refl (Hy ℝ) q37) (@Tropic.Step.prod_nz q5 q34 q35 q37 (@Eq.refl (Hy ℝ) q37) (Tropic.Step.prod_nz q5 q33 q24 q34 rfl q159 q183) q221))) :);
     have q335 := (Tropic.Mag.plus _ _ _ _ q328 _ (Tropic.Mag.plus _ _ _ _ q333 _ q334) :); have q362 := (Tropic.Step.prod_nz q5 q34 q35 q37 rfl (Tropic.Step.prod_nz q5 q33 q24 q34 rfl q159 q183) q221 :); have q458 := (fun
     (q284 : Tropic.Promo q5 true q37 q39) => have q363 := (Tropic.Step.cmp_link _ q44 _ _ (Tropic.Step.promo_cmp _ _ _ _ q284) q362 :); have q367 := (Tropic.Step.prod_nz _ q39 _ (Scale.R.val (tier z 21 * charge m U + q38) / Scale.R.val
     (tier z 19)) (Tropic.Op.divRow q5 q39 q26) q363 q366 :); have q368 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q5 _ 30 q39 37 rfl rfl) _ _ q360 _ _ (@Tropic.spot_intro q5 _ 31 _ 37 rfl rfl) (Tropic.Op.divRow q5 q39 q26) q367 :);
     have q369 := (Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q368) :); have q370 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q361) _ q369 :); have q387 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 31 _ 37 rfl rfl) _ _ q48 h q367 q386 :); have q388 := (Tropic.Mag.plus _ _ _ _ q387 _ (@Tropic.Mag.marked q5 _ q12 q11 _ q67 (@Tropic.Mag.rightMark q5 q12 _ q11 (@Tropic.Mag.rootMark q5 q12))) :);
     have q389 := (Tropic.Mag.plus _ _ _ _ q335 _ (Tropic.Mag.plus _ _ _ _ q370 _ q388) :); have q453 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q12 q44 q37 _ (@Tropic.spot_intro q5 _ 27 q37 37 (@Eq.refl (Hy ℝ) q37) rfl) q39 _
     (@Tropic.spot_intro q5 _ 30 q39 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q284) q362 (Tropic.Mag.twoMark q5 q12)) _ q452 :); have q454 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q12 _ (@Tropic.Mag.weak q5 _ q12 q44 q2 _
     (@Tropic.spot_intro q5 _ 22 q2 37 rfl rfl) q35 _ (@Tropic.spot_intro q5 _ 26 q35 37 rfl rfl) (Classical.byContradiction q219) q220 (Tropic.Mag.twoMark q5 q12)) _ (@Tropic.Mag.weak q5 _ q12 q44 q23 _ q400 q32 _
     (@Tropic.spot_intro q5 _ 33 q32 37 rfl rfl) q146 q149 (Tropic.Mag.twoMark q5 q12))) _ q453 :); have q455 := (Tropic.Mag.plus _ _ _ _ q389 _ (Tropic.Mag.plus _ _ _ _ q407 _ q454) :);
     have q456 := (Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q75 q74 q8 _ q455 (@Tropic.checked q5 _ _ 37 rfl rfl) :); have q457 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q296 q299) q456 :); (Tropic.Mag.finish _ _ q457 :) :);
     have q462 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q5 q37 true q39 q282 q283 q458) q461 :); have q468 := (fun (q106 : Tropic.Good q5 true false q21) => have q268 := (Tropic.Step.prod_sign q5 q21 q259 q260 rfl false false q106
     (@Iff.mp _ _ (@RTrop.le _ _ _) (@charge_nonneg z m _ U)) :); have q269 := (Tropic.X.D.good q5 true q37 false q260 q263 q267 q268 :); have q466 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q269 q462 q464) q280 q465 :);
     (Tropic.Step.prod_nz q5 q34 q35 q37 rfl (Tropic.Step.prod_nz q5 q33 q24 q34 rfl q159 q183) q221 (Tropic.Step.sign_zero _ _ q258 q466) :) :); have q470 := (fun (q105 : Tropic.Promo q5 true q23 q21) => Tropic.Step.promo_sign _ _ _ _ q105
     (Tropic.Step.sign_cover _ _ q468) :); have q471 := (Tropic.X.D.lack q5 q23 true q21 q262 (Tropic.X.NF.atom q5 q21) q470 :); have q496 := (fun (q104 : ¬Tropic.Promo q5 true q23 q22) => have q477 := (Tropic.X.D.lack q5 q23 true q22
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q261)) q476 q104 :); have q482 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q471 q472) (Tropic.X.D.negate _ _ _ _ _ q477 q479) q481 :);
     have q493 := (Tropic.X.D.plus _ _ _ _ _ _ q482 (Tropic.X.D.plus _ _ _ _ _ _ q128 q489 q491) q492 :); have q494 := (Tropic.X.D.doneNeg _ _ _ _ _ q493 (Tropic.X.NF.atom q5 q23) q124 :); (@Iff.mp (0 < q23) (¬Tropic.Good q5 true true q23)
     (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q23) (@And.left _ _ (@Q_large _)) q494 :) :); have q497 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q496) :); have q498 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 14 q22 37 rfl rfl) _ _ q48 q103 (Tropic.Step.cmp_link _ q44 _ _ q497 q149) _ (@Tropic.Mag.plus q5 _ q16 _ q231 _ (@Tropic.Mag.weak q5 _ q16 q44 q23 _ q400 q22 _
     (@Tropic.spot_intro q5 _ 14 q22 37 rfl rfl) q497 q149 (Tropic.Mag.twoMark q5 q16))) (@Tropic.checked q5 _ _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q498) :)
   exact Classical.byContradiction q500)

theorem score_leaks : Score (p := p) fun a U => -a.leaks U := by
  convert Score.sum (hw := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Scale.legal_neg J_2) (Plot.app (Plot.app (Plot.app (Seat.legal_leak J_2) (Plot.app
    (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›))
    (score_leak (p := p)) using 1
  funext a U
  have h := Scale.sum_mul (-1) (show Legal fun i => a.leak i U by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Seat.legal_leak J) (legal_auto a J)) ‹Plot x›) (legal_auto U J))
  simpa only [neg_one_mul,Seat.leaks] using h.symm

theorem score_deficit : Score (p := p) fun a U => -a.deficit U := by
  simp only [Seat.deficit, neg_add, ←mul_neg]
  exact (Score.minus_charge.mul (by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 21) 50 rfl)
                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                     let q5 := Ej 21
                                     let q6 := Tropic.Step.one q4
                                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Ej 50) q6) (@Iff.refl _) q2
                                     have q8 := Tropic.Step.cmp_link q4 (Scale.v z.G) (Ej 50) q6 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                                     let q9 := Scale.R.val (Scale.res z.G q5)
                                     let q10 := q5 - q9
                                     let q11 := Q 510000000
                                     let q12 := Tropic.Step.cost q4 q11
                                     have q13 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4
                                       (Tropic.fork q4 3 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 2 (Tropic.Step.cost q4 q5) 9 rfl rfl
                                     have q14 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G))
                                     have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                     have q16 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 21 rfl)
                                     have q17 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) q5 q6) (@Iff.refl _) q16
                                     let q18 := Tropic.Step.two q4
                                     have q19 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4
                                       (Tropic.fork q4 3 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 1 q5 9 rfl rfl
                                     have q20 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G))
                                     have q21 := Tropic.Mag.weak _ _ _ q18 _ _ q19 _ _ q13 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q17) q20
                                     have q22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q13 q15) _ q21
                                     have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 9 rfl rfl))) _ q22
                                     have q24 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4
                                       (Tropic.fork q4 3 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 0 q6 9 rfl rfl
                                     have q25 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                       (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                     have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q19 q17 q8 _ q23 q25
                                     have q27 := Tropic.Mag.joinOut _ _ _ _ q26 (@Tropic.Mag.forceOut q4 _ _ q5 q6 _ q24 _ _ (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) q7 q8 _ (@Tropic.Mag.weak q4 _ _ _ _ _
                                       (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) q6 _ q24 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rightMark q4 _ _ _ q14)) (@Tropic.checked q4 _ _ 9 rfl rfl))
                                     have q30 := fun (q28 : ¬Tropic.Cmp q4 (Scale.v z.G) q5 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q4 _ _ _ q27 (@Tropic.Mag.forceOut q4 _ _ _ q6 _ q24 q5 _ q19 q28 q8 _ q23 q25))
                                     have q31 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q5) (Classical.byContradiction q30)
                                     have q32 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q6 q10) (@Iff.refl _) q31
                                     let q36 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                     have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q40 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                       (Tropic.X.NF.setup q4))))
                                     have q41 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q39 q40
                                     have q42 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q9) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q9) q41
                                     have q44 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q45 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                                     have q46 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q39 q44 q45
                                     have q47 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                       (Tropic.X.NF.setup q4))))
                                     have q48 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q39 q47
                                     have q50 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q11)) (Tropic.Op.eqSub q4 (Ej 0) q11) (And.left (And.right (Ej_trigger 0)))
                                     have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q52 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps
                                       (Hy ℝ) (Tropic.X.NF.setup q4))))
                                     have q53 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q51 q52
                                     have q54 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q11) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q11) q53
                                     have q55 := Tropic.X.D.good _ _ q11 _ _ _ q54 (Tropic.Step.of_zero _ _ false q50)
                                     have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q57 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q56 q52
                                     have q58 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q5) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q5) q57
                                     have q59 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) q5)) (Tropic.Op.leSub q4 (Ej 0) q5) (@And.left _ _ (@Ej_trigger _))
                                     have q60 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q61 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q60 q56 q45
                                     have q62 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q58 q59) q61
                                     have q63 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                       (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                     have q64 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                       (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5
                                       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))))
                                     have q65 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q60 q63 q64
                                     have q66 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps
                                       (Hy ℝ) (Tropic.X.NF.setup q4))))
                                     have q67 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q56 q66
                                     have q75 := fun (q73 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Q_large _))
                                       (Tropic.Step.of_zero q4 q11 true q73)
                                     have q76 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G)) _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q24))
                                     have q77 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4
                                       (Tropic.fork q4 3 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 5 q12 9 rfl rfl
                                     have q78 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G)) _ _ q77
                                     have q82 := fun (q80 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q80)
                                     have q85 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4
                                       (Tropic.fork q4 3 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 6 q11 9 rfl rfl
                                     have q86 := @Iff.mp _ (¬Tropic.Cmp q4 q18 q11 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                     have q87 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                       (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))))) 9 rfl rfl
                                     have q89 := fun (q79 : Tropic.Cmp q4 q18 q12 q6) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _ q77 _ _ q24 q79 q82 (Tropic.Mag.rootMark q4 q18) :); have q84 := (Tropic.Mag.plus _ _ _ _
                                       (@Tropic.Mag.weak q4 _ q18 q18 q11 _ (@Tropic.spot_intro q4 _ 6 q11 9 rfl rfl) q12 _ q77 (@Tropic.Step.cost_lb q4 q11) q75 (@Tropic.Mag.rootMark q4 q18)) _ q83 :);
                                       have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q85 q86 q8 _ q84 q87 :); (Tropic.Mag.finish _ _ q88 :)
                                     have q90 := Tropic.Mag.weak _ _ _ q18 _ _ q77 _ _ (@Tropic.spot_intro q4 _ 6 q11 9 rfl rfl) (Tropic.Step.cost_ub _ _ q89) q82 q20
                                     have q95 := fun (q1 : ¬0 ≤ tier z 21) => have q35 := (fun (q34 : Tropic.Good q4 true false q9) => q1 (@Iff.mpr _ _ (@RTrop.le _ _ _) q34) :); have q37 := (Tropic.X.D.good q4 true q11 true q9
                                       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q36) (Tropic.X.NF.atom q4 q9) (Tropic.Step.sign_cover _ _ q35) :); have q71 := (fun (q33 : ¬Tropic.Promo q4 true q11 q10) =>
                                       have q43 := (Tropic.X.D.lack q4 q11 true q10 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q36) (@Cash.Proof.leaf (Hy ℝ)
                                       (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))) q42 q33 :); have q49 := (Tropic.X.D.plus _ _ _ _ _ _
                                       (Tropic.X.D.negate _ _ _ _ _ q37 q38) (Tropic.X.D.negate _ _ _ _ _ q43 q46) q48 :); have q68 := (Tropic.X.D.plus _ _ _ _ _ _ q49 (Tropic.X.D.plus _ _ _ _ _ _ q55 q62 q65) q67 :);
                                       have q69 := (Tropic.X.D.doneNeg _ _ _ _ _ q68 (Tropic.X.NF.atom q4 q11) q51 :); (@Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _
                                       (@Q_large _)) q69 :) :); have q72 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71) :); have q91 := (Tropic.Mag.plus _ _ _ _ q90 _ (@Tropic.Mag.weak q4 _ _ q18 q11 _ q85 q10 _
                                       (@Tropic.spot_intro q4 _ 4 q10 9 rfl rfl) q72 q75 q20) :); have q92 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q76 _ q78) _ q91 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                       (@Tropic.spot_intro q4 _ 4 q10 9 rfl rfl) _ _ q24 q32 (Tropic.Step.cmp_link _ q18 _ _ q72 q75) _ q92 (@Tropic.checked q4 _ _ 9 rfl rfl) :);
                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q93) :)
                                     exact Classical.byContradiction q95))).add (score_leaks.mul (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                      rename_i qi1
                                                                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                      have q3 := Input.instLightGMarks z
                                                                                                      have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 16 rfl)
                                                                                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                      let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                                      let q7 := Tropic.Step.one q6
                                                                                                      have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 14) (Ej 16) q7) (@Iff.refl _) q4
                                                                                                      have q9 := Tropic.Step.cmp_link q6 (Scale.v (EjS 16)) (Ej 16) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                                                      let q10 := Ej 20
                                                                                                      have q11 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 14))
                                                                                                        (Ej 16)) q10) (Scale.v z.G))
                                                                                                      have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                                                                                                      have q13 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                                                                                      let q14 := Scale.R.val (Scale.res z.G q10)
                                                                                                      let q15 := q10 - q14
                                                                                                      let q16 := Q 510000000
                                                                                                      let q17 := Tropic.Step.cost q6 q16
                                                                                                      have q18 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14)
                                                                                                                                            (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3 (fun h => Ej 16) fun h =>
                                                                                                                                            Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6
                                                                                                        (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50)) (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h =>
                                                                                                        q16))) }) 2 (Tropic.Step.cost q6 (Ej 14)) 9 rfl rfl
                                                                                                      have q19 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
                                                                                                      have q20 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 14) q7) (@Iff.refl _) q19
                                                                                                      let q21 := Tropic.Step.two q6
                                                                                                      have q22 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14)
                                                                                                                                            (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3 (fun h => Ej 16) fun h =>
                                                                                                                                            Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6
                                                                                                        (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50)) (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h =>
                                                                                                        q16))) }) 1 (Ej 14) 9 rfl rfl
                                                                                                      have q23 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 14))
                                                                                                        (Ej 16)) q10) (Scale.v z.G))
                                                                                                      have q24 := Tropic.Mag.weak _ _ _ q21 _ _ q22 _ _ q18 (Tropic.Step.cost_lb q6 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q20) q23
                                                                                                      have q25 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q18 q13) _ q24
                                                                                                      have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _
                                                                                                        (@Tropic.spot_intro q6 _ 0 q7 9 rfl rfl))) _ q25
                                                                                                      have q27 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14)
                                                                                                                                            (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3 (fun h => Ej 16) fun h =>
                                                                                                                                            Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6
                                                                                                        (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50)) (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h =>
                                                                                                        q16))) }) 0 q7 9 rfl rfl
                                                                                                      have q28 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14)
                                                                                                                                         (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3 (fun h => Ej 16) fun h =>
                                                                                                                                         Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6
                                                                                                        (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50)) (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h => q16))) })
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                                                                      have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q22 q20 q9 _ q26 q28
                                                                                                      have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q27)) _ (@Tropic.Mag.plus q6 _ _ _
                                                                                                        (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 4 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q12)) _
                                                                                                        (@Tropic.Mag.weak q6 _ _ q21 _ _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 9 rfl rfl)
                                                                                                        (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q8) q23))
                                                                                                      have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (@Tropic.spot_intro q6 _ 3 _ 9 rfl rfl) q8 q9 _ q30 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                                                                      have q32 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 20 rfl)
                                                                                                      have q33 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 16) q10 q7) (@Iff.refl _) q32
                                                                                                      have q34 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14)
                                                                                                                                            (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3 (fun h => Ej 16) fun h =>
                                                                                                                                            Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6
                                                                                                        (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50)) (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h =>
                                                                                                        q16))) }) 5 q10 9 rfl rfl
                                                                                                      have q35 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14)
                                                                                                                                            (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3 (fun h => Ej 16) fun h =>
                                                                                                                                            Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6
                                                                                                        (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50)) (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h =>
                                                                                                        q16))) }) 6 (Tropic.Step.cost q6 q10) 9 rfl rfl
                                                                                                      have q36 := Tropic.Mag.weak _ _ _ q21 _ _ q34 _ _ q35 (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_z _ _ _ _ q33) q23
                                                                                                      have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q10 _ (@Tropic.spot_intro q6 _ 6 _ 9 rfl rfl)
                                                                                                        (@Tropic.Mag.rightMark q6 _ _ q10 (Tropic.Mag.leftMark _ _ _ _ q11))) _ q36
                                                                                                      have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q27)) _ q37
                                                                                                      have q39 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14)
                                                                                                                                         (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3 (fun h => Ej 16) fun h =>
                                                                                                                                         Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6
                                                                                                        (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50)) (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h => q16))) })
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))))) 9 rfl rfl
                                                                                                      have q40 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q34 q33 q9 _ q38 q39
                                                                                                      have q41 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q31) q40
                                                                                                      have q42 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 20) 50 rfl)
                                                                                                      have q43 := @Iff.mp _ (¬Tropic.Cmp q6 q10 (Ej 50) q7) (@Iff.refl _) q42
                                                                                                      have q44 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 7 _ 9 rfl rfl) _ _ q27 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q43)
                                                                                                        (@Tropic.Mag.rightMark q6 _ _ _ q11)
                                                                                                      have q45 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14)
                                                                                                                                            (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3 (fun h => Ej 16) fun h =>
                                                                                                                                            Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6
                                                                                                        (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50)) (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h =>
                                                                                                        q16))) }) 7 (Ej 50) 9 rfl rfl
                                                                                                      have q46 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14)
                                                                                                                                         (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3 (fun h => Ej 16) fun h =>
                                                                                                                                         Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6
                                                                                                        (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50)) (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h => q16))) })
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))))) 9 rfl rfl
                                                                                                      have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q45 q43 q9 _ q44 q46
                                                                                                      have q50 := fun (q48 : ¬Tropic.Cmp q6 (Scale.v z.G) q10 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 _ _ _
                                                                                                        (Tropic.Mag.joinOut _ _ _ _ q41 q47) (@Tropic.Mag.forceOut q6 _ _ _ q7 _ q27 q10 _ q34 q48 q9 _ q38 q39))
                                                                                                      have q51 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q10) (Classical.byContradiction q50)
                                                                                                      have q52 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) q7 q15) (@Iff.refl _) q51
                                                                                                      let q55 := Scale.R.val m.lip
                                                                                                      have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q55 (nat_lit 1)
                                                                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                      have q59 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                                                                        (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                                                                                      have q60 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q58 q59
                                                                                                      have q61 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 14) q55) (Tropic.X.NF.atom q6 (Ej 14)) (Tropic.X.NF.atom q6 q55) q60
                                                                                                      have q62 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 14) q55)) (Tropic.Op.leSub q6 (Ej 14) q55) (@And.right _ _
                                                                                                        (@lip_size z qi1 m))
                                                                                                      have q63 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1)
                                                                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                      have q64 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                                                                                                      have q65 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q58 q63 q64
                                                                                                      have q66 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q61 q62) q65
                                                                                                      have q67 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q55 (nat_lit 1)
                                                                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                      have q69 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                                                        (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                                                                                      have q70 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q58 q69
                                                                                                      have q71 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Ej 0) q16)) (Tropic.Op.eqSub q6 (Ej 0) q16) (And.left (And.right
                                                                                                        (Ej_trigger 16)))
                                                                                                      have q72 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1)
                                                                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                      have q73 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                                                                        (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                                                                                      have q74 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q72 q73
                                                                                                      have q75 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) q16) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 q16) q74
                                                                                                      have q76 := Tropic.X.D.good _ _ q16 _ _ _ q75 (Tropic.Step.of_zero _ _ false q71)
                                                                                                      have q77 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1)
                                                                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                      have q78 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q77 q73
                                                                                                      have q79 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) (Ej 14)) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6
                                                                                                        (Ej 14)) q78
                                                                                                      have q80 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) (Ej 14))) (Tropic.Op.leSub q6 (Ej 0) (Ej 14)) (@And.left _ _
                                                                                                        (@Ej_trigger _))
                                                                                                      have q81 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1)
                                                                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                      have q82 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q81 q77 q64
                                                                                                      have q83 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q79 q80) q82
                                                                                                      have q84 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                                                        (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ)
                                                                                                        (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                                                        (Tropic.X.NF.setup q6))))
                                                                                                      have q85 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ)
                                                                                                        (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                                                        (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6)
                                                                                                        (Ej 14) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
                                                                                                      have q86 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q81 q84 q85
                                                                                                      have q87 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                                                        (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                                                                                      have q88 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q77 q87
                                                                                                      have q92 := fun (q57 : ¬Tropic.Promo q6 true q16 q55) => have q68 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q6 q16 _ q55 _
                                                                                                        (Tropic.X.NF.atom q6 q55) q57) q67 :); have q89 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q68 q66 q70)
                                                                                                        (Tropic.X.D.plus _ _ _ _ _ _ q76 q83 q86) q88 :); have q90 := (Tropic.X.D.doneNeg _ _ _ _ _ q89 (Tropic.X.NF.atom q6 q16) q72 :);
                                                                                                        (@Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q16) (@And.left _ _ (@Q_large _)) q90 :)
                                                                                                      have q94 := fun (q56 : ¬Tropic.Good q6 true false q55) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q92)
                                                                                                        (Tropic.Step.sign_cover _ _ q56)
                                                                                                      have q95 := Tropic.X.D.good q6 true (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                                                                                                        (@Scale.R.val z.G 2) q55) false q55 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                                                                        (Tropic.X.NF.setup q6) q55 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q55)
                                                                                                        (Classical.byContradiction q94)
                                                                                                      have q96 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q55 (nat_lit 1) (@Cash.Proof.eps
                                                                                                        (Hy ℝ) (Tropic.X.NF.setup q6)))
                                                                                                      have q97 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q96 rfl
                                                                                                      have q98 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q95 q97) (@Tropic.X.NF.scale q6 q55 _ _ _ 0 2 1 0 rfl
                                                                                                        (@Tropic.Op.scaleMul q6 _ q55 _ 1 2 rfl (@Tropic.Op.castRow q6 2)) (Tropic.X.NF.atom q6 q55) q97)
                                                                                                      let q99 := Scale.R.val (2 * m.lip) * Scale.R.val (tier z 20)
                                                                                                      let q103 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                                                                      have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                      have q106 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                      have q107 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                                                                        (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                                                                                      have q108 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q106 q107
                                                                                                      have q109 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q10 q14) (Tropic.X.NF.atom q6 q10) (Tropic.X.NF.atom q6 q14) q108
                                                                                                      have q111 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1)
                                                                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                      have q112 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q106 q111 q64
                                                                                                      have q113 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                                                        (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                                                                                      have q114 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q106 q113
                                                                                                      have q116 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1)
                                                                                                        (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                      have q117 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q116 q73
                                                                                                      have q118 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) q10) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 q10) q117
                                                                                                      have q119 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) q10)) (Tropic.Op.leSub q6 (Ej 0) q10) (@And.left _ _
                                                                                                        (@Ej_trigger _))
                                                                                                      have q120 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q81 q116 q64
                                                                                                      have q121 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q118 q119) q120
                                                                                                      have q122 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                                                        (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ)
                                                                                                        (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                                                        (Tropic.X.NF.setup q6))))
                                                                                                      have q123 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ)
                                                                                                        (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                                                        (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10
                                                                                                        (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
                                                                                                      have q124 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q81 q122 q123
                                                                                                      have q125 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q116 q87
                                                                                                      have q133 := fun (q131 : Tropic.Good q6 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6
                                                                                                        (Tropic.Step.zero q6) q16) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q16 true q131)
                                                                                                      have q134 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 14))
                                                                                                        (Ej 16)) q10) (Scale.v z.G)) _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q27))
                                                                                                      have q135 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14)
                                                                                                                                             (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3 (fun h => Ej 16)
                                                                                                                                             fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10)
                                                                                                        (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50)) (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17)
                                                                                                        fun h => q16))) }) 9 q17 9 rfl rfl
                                                                                                      have q136 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 14))
                                                                                                        (Ej 16)) q10) (Scale.v z.G)) _ _ q135
                                                                                                      have q140 := fun (q138 : Tropic.Good q6 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q138)
                                                                                                      have q146 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14)
                                                                                                                                             (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3 (fun h => Ej 16)
                                                                                                                                             fun h => Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10)
                                                                                                        (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50)) (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17)
                                                                                                        fun h => q16))) }) 10 q16 9 rfl rfl
                                                                                                      have q147 := @Iff.mp _ (¬Tropic.Cmp q6 q21 q16 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                                                      have q148 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 14)
                                                                                                                                          (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 3 (fun h => Ej 16) fun h =>
                                                                                                                                          Tropic.Step.cost q6 (Ej 16)))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6
                                                                                                        (fun h => Tropic.Step.cost q6 q10) fun h => Ej 50)) (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q17) fun h => q16))) })
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9)))
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))))))) 9 rfl rfl
                                                                                                      have q150 := fun (q137 : Tropic.Cmp q6 q21 q17 q7) => have q141 := (Tropic.Mag.weak _ _ _ _ _ _ q135 _ _ q27 q137 q140
                                                                                                        (Tropic.Mag.rootMark q6 q21) :); have q142 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q21 _ (@Tropic.Mag.negUnit q6 _ _
                                                                                                        (@Tropic.Mag.ofOne q6 _ _ q27))) _ q141 :); have q143 := (Tropic.Mag.forceMark _ _ _ _ _ q135 _ q142
                                                                                                        (@Tropic.checked q6 _ _ 9 rfl rfl) :); have q144 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q135 q143) _
                                                                                                        (@Tropic.Mag.weak q6 _ q21 q21 q16 _ (@Tropic.spot_intro q6 _ 10 q16 9 rfl rfl) q17 _ q135 (@Tropic.Step.cost_lb q6 q16) q133
                                                                                                        (Tropic.Mag.rootMark q6 q21)) :); have q145 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q21 _
                                                                                                        (@Tropic.Mag.ofOne q6 _ _ q27)) _ q144 :); have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q146 q147 q9 _ q145 q148 :);
                                                                                                        (Tropic.Mag.finish _ _ q149 :)
                                                                                                      have q151 := Tropic.Mag.weak _ _ _ q21 _ _ q135 _ _ (@Tropic.spot_intro q6 _ 10 q16 9 rfl rfl) (Tropic.Step.cost_ub _ _ q150) q140 q23
                                                                                                      have q156 := fun (q1 : ¬0 ≤ 2 * m.lip * tier z 20) => have q102 := (fun (q54 : Tropic.Good q6 true false q14) =>
                                                                                                        have q100 := (Tropic.Step.prod_sign q6 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                                                                                                        (@Scale.R.val z.G 2) q55) q14 q99 rfl false false q98 q54 :); have q101 := (@Iff.mpr _ (Tropic.Good q6 true false q99) (@RTrop.le z.G 0
                                                                                                        (2 * m.lip * tier z 20)) q100 :); (q1 q101 :) :); have q104 := (Tropic.X.D.good q6 true q16 true q14 (@Cash.Proof.leaf (Hy ℝ)
                                                                                                        (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q103) (Tropic.X.NF.atom q6 q14) (Tropic.Step.sign_cover _ _ q102) :); have q129 := (fun
                                                                                                        (q53 : ¬Tropic.Promo q6 true q16 q15) => have q110 := (Tropic.X.D.lack q6 q16 true q15 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6)
                                                                                                        (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q103) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩)
                                                                                                        (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q109 q53 :);
                                                                                                        have q115 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q104 q105) (Tropic.X.D.negate _ _ _ _ _ q110 q112) q114 :);
                                                                                                        have q126 := (Tropic.X.D.plus _ _ _ _ _ _ q115 (Tropic.X.D.plus _ _ _ _ _ _ q76 q121 q124) q125 :);
                                                                                                        have q127 := (Tropic.X.D.doneNeg _ _ _ _ _ q126 (Tropic.X.NF.atom q6 q16) q72 :); (@Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16)
                                                                                                        (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q16) (@And.left _ _ (@Q_large _)) q127 :) :); have q130 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                                        (Classical.byContradiction q129) :); have q152 := (Tropic.Mag.plus _ _ _ _ q151 _ (@Tropic.Mag.weak q6 _ _ q21 q16 _ q146 q15 _
                                                                                                        (@Tropic.spot_intro q6 _ 8 q15 9 rfl rfl) q130 q133 q23) :); have q153 := (Tropic.Mag.plus _ _ _ _
                                                                                                        (Tropic.Mag.plus _ _ _ _ q134 _ q136) _ q152 :); have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                        (@Tropic.spot_intro q6 _ 8 q15 9 rfl rfl) _ _ q27 q52 (Tropic.Step.cmp_link _ q21 _ _ q130 q133) _ q153
                                                                                                        (@Tropic.checked q6 _ _ 9 rfl rfl) :); have q155 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q47) q154 :);
                                                                                                        (Tropic.Mag.finish _ _ q155 :)
                                                                                                      exact Classical.byContradiction q156)))

theorem score_security : Score (p := p) fun a U => -a.security U := by
  simp only [Seat.security, ←neg_div]
  exact score_deficit.div (by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 50 rfl)
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               let q5 := Ej 19
                               let q6 := Tropic.Step.one q4
                               have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Ej 50) q6) (@Iff.refl _) q2
                               have q8 := Tropic.Step.cmp_link q4 (Scale.v z.G) (Ej 50) q6 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                               let q9 := Scale.R.val (Scale.res z.G q5)
                               let q10 := q5 - q9
                               let q11 := Q 510000000
                               let q12 := Tropic.Step.cost q4 q11
                               have q13 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 2 (Tropic.Step.cost q4 q5) 9 rfl rfl
                               have q14 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G))
                               have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                               have q16 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 19 rfl)
                               have q17 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) q5 q6) (@Iff.refl _) q16
                               let q18 := Tropic.Step.two q4
                               have q19 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 1 q5 9 rfl rfl
                               have q20 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G))
                               have q21 := Tropic.Mag.weak _ _ _ q18 _ _ q19 _ _ q13 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q17) q20
                               have q22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q13 q15) _ q21
                               have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 9 rfl rfl))) _ q22
                               have q24 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 0 q6 9 rfl rfl
                               have q25 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 9 1))))))) 9 rfl rfl
                               have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q19 q17 q8 _ q23 q25
                               have q27 := Tropic.Mag.joinOut _ _ _ _ q26 (@Tropic.Mag.forceOut q4 _ _ q5 q6 _ q24 _ _ (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) q7 q8 _ (@Tropic.Mag.weak q4 _ _ _ _ _
                                 (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) q6 _ q24 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rightMark q4 _ _ _ q14)) (@Tropic.checked q4 _ _ 9 rfl rfl))
                               have q30 := fun (q28 : ¬Tropic.Cmp q4 (Scale.v z.G) q5 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q4 _ _ _ q27 (@Tropic.Mag.forceOut q4 _ _ _ q6 _ q24 q5 _ q19 q28 q8 _ q23 q25))
                               have q31 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q5) (Classical.byContradiction q30)
                               have q32 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q6 q10) (@Iff.refl _) q31
                               let q36 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                               have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q40 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                 (Tropic.X.NF.setup q4))))
                               have q41 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q39 q40
                               have q42 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q9) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q9) q41
                               have q44 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q45 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                               have q46 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q39 q44 q45
                               have q47 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                 (Tropic.X.NF.setup q4))))
                               have q48 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q39 q47
                               have q50 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q11)) (Tropic.Op.eqSub q4 (Ej 0) q11) (And.left (And.right (Ej_trigger 0)))
                               have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q52 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                 (Tropic.X.NF.setup q4))))
                               have q53 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q51 q52
                               have q54 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q11) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q11) q53
                               have q55 := Tropic.X.D.good _ _ q11 _ _ _ q54 (Tropic.Step.of_zero _ _ false q50)
                               have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q57 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q56 q52
                               have q58 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q5) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q5) q57
                               have q59 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) q5)) (Tropic.Op.leSub q4 (Ej 0) q5) (@And.left _ _ (@Ej_trigger _))
                               have q60 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q61 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q60 q56 q45
                               have q62 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q58 q59) q61
                               have q63 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                 (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                               have q64 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                 (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5
                                 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))))
                               have q65 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q60 q63 q64
                               have q66 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                 (Tropic.X.NF.setup q4))))
                               have q67 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q56 q66
                               have q75 := fun (q73 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Q_large _))
                                 (Tropic.Step.of_zero q4 q11 true q73)
                               have q76 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G)) _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q24))
                               have q77 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 5 q12 9 rfl rfl
                               have q78 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G)) _ _ q77
                               have q82 := fun (q80 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q80)
                               have q85 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 6 q11 9 rfl rfl
                               have q86 := @Iff.mp _ (¬Tropic.Cmp q4 q18 q11 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                               have q87 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                 (fun h => Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 9 5)))))) 9 rfl rfl
                               have q89 := fun (q79 : Tropic.Cmp q4 q18 q12 q6) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _ q77 _ _ q24 q79 q82 (Tropic.Mag.rootMark q4 q18) :); have q84 := (Tropic.Mag.plus _ _ _ _
                                 (@Tropic.Mag.weak q4 _ q18 q18 q11 _ (@Tropic.spot_intro q4 _ 6 q11 9 rfl rfl) q12 _ q77 (@Tropic.Step.cost_lb q4 q11) q75 (@Tropic.Mag.rootMark q4 q18)) _ q83 :);
                                 have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q85 q86 q8 _ q84 q87 :); (Tropic.Mag.finish _ _ q88 :)
                               have q90 := Tropic.Mag.weak _ _ _ q18 _ _ q77 _ _ (@Tropic.spot_intro q4 _ 6 q11 9 rfl rfl) (Tropic.Step.cost_ub _ _ q89) q82 q20
                               have q95 := fun (q1 : ¬0 ≤ tier z 19) => have q35 := (fun (q34 : Tropic.Good q4 true false q9) => q1 (@Iff.mpr _ _ (@RTrop.le _ _ _) q34) :); have q37 := (Tropic.X.D.good q4 true q11 true q9 (@Cash.Proof.leaf
                                 (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q36) (Tropic.X.NF.atom q4 q9) (Tropic.Step.sign_cover _ _ q35) :); have q71 := (fun (q33 : ¬Tropic.Promo q4 true q11 q10) =>
                                 have q43 := (Tropic.X.D.lack q4 q11 true q10 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q36) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
                                 (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))) q42 q33 :); have q49 := (Tropic.X.D.plus _ _ _ _ _ _
                                 (Tropic.X.D.negate _ _ _ _ _ q37 q38) (Tropic.X.D.negate _ _ _ _ _ q43 q46) q48 :); have q68 := (Tropic.X.D.plus _ _ _ _ _ _ q49 (Tropic.X.D.plus _ _ _ _ _ _ q55 q62 q65) q67 :);
                                 have q69 := (Tropic.X.D.doneNeg _ _ _ _ _ q68 (Tropic.X.NF.atom q4 q11) q51 :); (@Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _
                                 (@Q_large _)) q69 :) :); have q72 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71) :); have q91 := (Tropic.Mag.plus _ _ _ _ q90 _ (@Tropic.Mag.weak q4 _ _ q18 q11 _ q85 q10 _
                                 (@Tropic.spot_intro q4 _ 4 q10 9 rfl rfl) q72 q75 q20) :); have q92 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q76 _ q78) _ q91 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                 (@Tropic.spot_intro q4 _ 4 q10 9 rfl rfl) _ _ q24 q32 (Tropic.Step.cmp_link _ q18 _ _ q72 q75) _ q92 (@Tropic.checked q4 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q93) :)
                               exact Classical.byContradiction q95))
