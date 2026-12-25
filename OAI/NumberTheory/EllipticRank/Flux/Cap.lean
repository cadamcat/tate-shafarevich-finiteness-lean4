-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Menu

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

namespace Seat.Rated

variable {a : p.Seat} (h : a.Rated) (d : Menu p)
include h

theorem D_cap : d.D a ⊤ ≤ a.X.dim / 1000 := by
  unfold Menu.D
  rw [div_le_iff₀ d.denom_pos, Menu.denom, ← Scale.sum_mul _ (by exact fun I => plot_fun fun J r x a => Plot.app (legal_target p J) (Plot.app (legal_ieval_const d J) ‹Plot x›))]
  exact Scale.sum_mono (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (legal_price J) (legal_auto a J)) (Plot.app (legal_ieval_const d J) ‹Plot x›)) (legal_auto ⊤ J))
    (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (Obj.dim a.X / 1000) J)) (Plot.app (legal_target p J) (Plot.app (legal_ieval_const d J) ‹Plot x›)))
    (fun i => (h.cap _).trans_eq (by ring))

theorem D_mono {U V} (hu : a.Safe U) (hv : a.Safe V) (le : U ≤ V) :
    (d.D a U).val ≤ₐ[feeScale.v] (d.D a V).val := by
  obtain ⟨_,j,_,g⟩ := Menu.page_squeeze (hf := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Plot.app (legal_price J) (legal_auto a J)) (Plot.app (legal_ieval_const d J) ‹Plot x›))
                                                    (legal_auto U J))) (Plot.app (Plot.app (Plot.app (legal_price J) (legal_auto a J)) (Plot.app (legal_ieval_const d J) ‹Plot x›)) (legal_auto V J))) fun i => a.price (d i) U - a.price
    (d i) V
  rw [Scale.sum_sub (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (legal_price J) (legal_auto a J)) (Plot.app (legal_ieval_const d J) ‹Plot x›)) (legal_auto U J))
    (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (legal_price J) (legal_auto a J)) (Plot.app (legal_ieval_const d J) ‹Plot x›)) (legal_auto V J))] at g
  have g' := div_le_div_of_nonneg_right g d.denom_pos.le
  rw [sub_div] at g'
  unfold Menu.D
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ _
   have q2 := @instSmallGPage _ qi1
   let q3 := Scale.R.val ((Scale.sum fun i => price a (ieval d i) U) / Menu.denom d)
   let q4 := Scale.R.val ((Scale.sum fun i => price a (ieval d i) V) / Menu.denom d)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := q3 - q4
   let q10 := max q9 0
   let q11 := Tropic.Step.zero q7
   let q12 := Tropic.Op.sub q7 q10 q11
   let q14 := Tropic.Step.one q7
   have q16 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q17 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) (Ej 5) q14) (@Iff.refl _) q16
   have q18 := Tropic.Step.cmp_link q7 (Scale.v compileScale) (Ej 5) q14 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q17)
   have q19 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q20 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ (Tropic.Op.subRow q7 q10 q11) (Tropic.X.NF.atom q7 q10) (@Eq.refl (Hy ℝ) q11) q19
   let q25 := Scale.R.val (Menu.denom d)
   let q26 := Tropic.Op.inv q7 q25
   let q27 := Scale.R.val (Scale.sum fun i => price a (ieval d i) U)
   let q28 := q27 / q25
   have q29 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q30 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q27 _ _ _ 1 q29
   have q31 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 (@Eq.refl Bool true)
   have q32 := Tropic.X.NF.mul _ q27 _ q28 _ _ _ (Tropic.Op.divRow q7 q27 q25) (Tropic.X.NF.atom q7 q27) (Tropic.X.NF.atom q7 q26) q31
   let q33 := Scale.R.val (Scale.sum fun i => price a (ieval d i) V)
   let q34 := q33 / q25
   have q35 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q33 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q36 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q26 _ _ _ 1 q35
   have q37 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 (@Eq.refl Bool true)
   have q38 := Tropic.X.NF.mul _ q33 _ q34 _ _ _ (Tropic.Op.divRow q7 q33 q25) (Tropic.X.NF.atom q7 q33) (Tropic.X.NF.atom q7 q26) q37
   let q39 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q27 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q7))))
   let q40 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q33 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q42 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q39
   have q43 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q41 q42
   have q44 := Tropic.X.NF.sub q7 q28 q34 q9 q39 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q40) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q39 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q40))
     (Tropic.Op.subRow q7 q28 q34) q32 q38 q43
   have q45 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q27 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q46 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q48 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q46 q47
   have q49 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q45 q48 q47
   have q50 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q10 q9) (Tropic.X.NF.atom q7 q10) q44 q49
   have q55 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
   have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q57 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q46 q56 q55
   have q58 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q45 q57 q55
   let q60 := Scale.R.val (Scale.res z.G (Ej 19))
   let q61 := Scale.R.val (price a (ieval d j) U)
   have q62 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q63 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q60 _ _ _ 1 q62
   have q64 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 (@Eq.refl Bool true)
   let q65 := Scale.R.val (price a (ieval d j) V)
   have q66 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q65 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q67 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q60 _ _ _ 1 q66
   have q68 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q67 (@Eq.refl Bool true)
   let q69 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q60 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   let q70 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q60 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q65 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
   have q71 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q69) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q70)
   have q72 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q64 q68 q71
   let q73 := q61 - q65
   let q74 := tier z 19
   let q75 := price a (ieval d j) U - price a (ieval d j) V
   let q76 := Scale.R.val q74 * Scale.R.val q75
   have q77 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q65 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q78 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q79 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q77 q78
   have q80 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q61 q65) (Tropic.X.NF.atom q7 q61) (Tropic.X.NF.atom q7 q65) q79
   have q81 := Tropic.X.NF.mul q7 q60 q73 q76 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q60 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.node
     (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q65 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q70) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q69)) (@Eq.refl (Hy ℝ) q76) (Tropic.X.NF.atom q7 q60) q80 q72
   have q82 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q7) q70
   have q83 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q26 _ _ _ 1 q82
   have q84 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q83 rfl
   have q85 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q7) q69
   have q86 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q26 _ _ _ 1 q85
   have q87 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
   have q88 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26 (nat_lit 1) q70)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26 (nat_lit 1) q69))
   have q89 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q84 q87 q88
   let q90 := Scale.R.val (q74 * q75) / q25
   have q91 := Tropic.X.NF.mul _ q76 _ q90 _ _ _ (@Tropic.Op.divRow q7 _ q25) q81 (Tropic.X.NF.atom q7 q26) q89
   let q93 := Tropic.Step.cost q7 (Scale.v compileScale)
   let q94 := Tropic.Op.inv q7 q60
   let q95 := q25 / Scale.R.val q74
   have q96 := Tropic.spot_intro q7 ({ base := 25, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q93) fun h => q14) (Tropic.fork q7 2 (fun h => Scale.v compileScale) fun h => Ej 5))
                                         (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 (Ej 5)) fun h => Ej 10) (Tropic.fork q7 6 (fun h => max (q61 - q65) 0) fun h => q25))) (Tropic.fork q7 11 (Tropic.fork q7 9
     (Tropic.fork q7 8 (fun h => q26) fun h => q10) (Tropic.fork q7 10 (fun h => q60) fun h => q73)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q76) fun h => q90) (Tropic.fork q7 14 (fun h => q94) fun h => q95))) }) 4
     (Tropic.Step.cost q7 (Ej 5)) 25 rfl rfl
   let q97 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Ej 0) (Ej 5)) (Scale.v feeScale)
   have q98 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q97)
   have q99 := Tropic.Mag.marked _ _ _ _ _ q96 (Tropic.Mag.rightMark _ _ _ _ q98)
   have q100 := Tropic.Mag.plus _ _ _ _ q99 _ (@Tropic.Mag.weak q7 _ q97 q8 _ _ (@Tropic.spot_intro q7 _ 3 _ 25 rfl rfl) _ _ q96 (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.twoMark q7 q97))
   have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q14 25 rfl rfl))) _ q100
   have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 1 q14 25 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 3 _ 25 rfl rfl) q17 q18 _ q101 (@Tropic.checked q7 _ _ 25 rfl (@Eq.refl Bool true))
   have q103 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 10 rfl)
   have q104 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 5) (Ej 10) q14) (@Iff.refl _) q103
   have q105 := Tropic.spot_intro q7 ({ base := 25, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q93) fun h => q14) (Tropic.fork q7 2 (fun h => Scale.v compileScale) fun h => Ej 5))
                                          (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 (Ej 5)) fun h => Ej 10) (Tropic.fork q7 6 (fun h => max (q61 - q65) 0) fun h => q25))) (Tropic.fork q7 11 (Tropic.fork q7 9
     (Tropic.fork q7 8 (fun h => q26) fun h => q10) (Tropic.fork q7 10 (fun h => q60) fun h => q73)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q76) fun h => q90) (Tropic.fork q7 14 (fun h => q94) fun h => q95))) }) 5
     (Ej 10) 25 rfl rfl
   have q106 := Tropic.spot_intro q7 ({ base := 25, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q93) fun h => q14) (Tropic.fork q7 2 (fun h => Scale.v compileScale) fun h => Ej 5))
                                          (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 (Ej 5)) fun h => Ej 10) (Tropic.fork q7 6 (fun h => max (q61 - q65) 0) fun h => q25))) (Tropic.fork q7 11 (Tropic.fork q7 9
     (Tropic.fork q7 8 (fun h => q26) fun h => q10) (Tropic.fork q7 10 (fun h => q60) fun h => q73)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q76) fun h => q90) (Tropic.fork q7 14 (fun h => q94) fun h => q95))) }) 1 q14 25 rfl rfl
   have q107 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q97)
   have q108 := Tropic.Mag.weak _ _ _ _ _ _ q105 _ _ q106 (And.right (EjS_cmp 10)) (Tropic.Step.cmp_z _ _ _ _ q104) q107
   have q109 := Tropic.checked q7 ({ base := 25, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q93) fun h => q14) (Tropic.fork q7 2 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q7 5
                                       (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 (Ej 5)) fun h => Ej 10) (Tropic.fork q7 6 (fun h => max (q61 - q65) 0) fun h => q25))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h =>
     q26) fun h => q10) (Tropic.fork q7 10 (fun h => q60) fun h => q73)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q76) fun h => q90) (Tropic.fork q7 14 (fun h => q94) fun h => q95))) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) 25 rfl rfl
   have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ q106 _ _ q105 q104 q18 _ q108 q109
   have q113 := Iff.mp (@RTrop.lt z.G 0 (Menu.denom d / q74)) (@And.left _ _ (@And.right _ _ (@Menu.denom_size z qi1 m p d)))
   have q115 := Iff.mp (@RTrop.lt z.G 0 (Menu.denom d)) (@And.left _ _ (@Menu.denom_size z qi1 m p d))
   have q117 := fun (q114 : ¬Tropic.Good q7 true false q26) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q25) (¬Tropic.Good q7 true true q25) (Tropic.Op.ltNot q7 q11 q25) q115 (@Iff.mp _ _
     (@Tropic.Step.inv_good q7 q25 q26 rfl _ _) (@Tropic.Step.sign_cover q7 q26 q114))
   have q118 := Iff.mp (Tropic.Step.inv_good q7 q25 q26 rfl true false) (Classical.byContradiction q117)
   let q120 := Scale.R.val (Menu.denom d / q74)
   have q122 := fun (q112 : ¬Tropic.Good q7 true false q60) => have q119 := (Tropic.Step.prod_sign q7 q25 q94 q95 (Tropic.Op.divRow q7 q25 q60) false true q118 (@Iff.mpr _ _ (@Tropic.Step.inv_good q7 q60 q94 rfl _ _)
     (@Tropic.Step.sign_cover q7 q60 q112)) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q120) (¬Tropic.Good q7 true true q95) (Tropic.Op.ltNot q7 q11 q95) q113 q119 :)
   have q123 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q65 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q125 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (max (q61 - q65) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q7))))
   have q126 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q124 q125
   have q127 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q123 q126 q125
   have q128 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 (max (q61 - q65) 0) q73) (Tropic.X.NF.atom q7 (max (q61 - q65) 0)) q80 q127
   have q129 := Tropic.X.D.good _ true q73 false _ _ q128 (Tropic.Op.maxX q7 q73 q11)
   have q131 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (max (q61 - q65) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q132 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (max (q61 - q65) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q133 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q65 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q134 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q132 q133
   have q135 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q65 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q136 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q134 q135
   have q138 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q123 q124 q55
   have q151 := fun (q147 : Tropic.Good q7 false false q25) => have q148 := (Iff.mpr (Tropic.Step.inv_good q7 q25 q26 rfl false false) q147 :); have q149 := (Iff.mp (Tropic.Step.inv_good q7 q25 q26 rfl true true)
     (Tropic.Step.of_zero _ _ true q148) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q25) (¬Tropic.Good q7 true true q25) (Tropic.Op.ltNot q7 q11 q25) q115 q149 :)
   have q152 := Tropic.spot_intro q7 ({ base := 25, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q93) fun h => q14) (Tropic.fork q7 2 (fun h => Scale.v compileScale) fun h => Ej 5))
                                          (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 (Ej 5)) fun h => Ej 10) (Tropic.fork q7 6 (fun h => max (q61 - q65) 0) fun h => q25))) (Tropic.fork q7 11 (Tropic.fork q7 9
     (Tropic.fork q7 8 (fun h => q26) fun h => q10) (Tropic.fork q7 10 (fun h => q60) fun h => q73)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q76) fun h => q90) (Tropic.fork q7 14 (fun h => q94) fun h => q95))) }) 7 q25 25 rfl rfl
   have q153 := Tropic.spot_intro q7 ({ base := 25, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q93) fun h => q14) (Tropic.fork q7 2 (fun h => Scale.v compileScale) fun h => Ej 5))
                                          (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 (Ej 5)) fun h => Ej 10) (Tropic.fork q7 6 (fun h => max (q61 - q65) 0) fun h => q25))) (Tropic.fork q7 11 (Tropic.fork q7 9
     (Tropic.fork q7 8 (fun h => q26) fun h => q10) (Tropic.fork q7 10 (fun h => q60) fun h => q73)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q76) fun h => q90) (Tropic.fork q7 14 (fun h => q94) fun h => q95))) }) 8 q26 25 rfl rfl
   have q154 := Tropic.Mag.ofInv _ _ _ _ q152 _ _ q153 (@Eq.refl (Hy ℝ) q26) q151
   have q155 := Tropic.Mag.ofUnit _ _ q97 _ (Tropic.Mag.negUnit _ _ _ q154)
   have q156 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q97 _ (@Tropic.Mag.ofOne q7 _ _ q106)) _ q155
   have q161 := Tropic.spot_intro q7 ({ base := 25, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q93) fun h => q14) (Tropic.fork q7 2 (fun h => Scale.v compileScale) fun h => Ej 5))
                                          (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 (Ej 5)) fun h => Ej 10) (Tropic.fork q7 6 (fun h => max (q61 - q65) 0) fun h => q25))) (Tropic.fork q7 11 (Tropic.fork q7 9
     (Tropic.fork q7 8 (fun h => q26) fun h => q10) (Tropic.fork q7 10 (fun h => q60) fun h => q73)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q76) fun h => q90) (Tropic.fork q7 14 (fun h => q94) fun h => q95))) }) 10 q60 25 rfl rfl
   have q162 := Tropic.spot_intro q7 ({ base := 25, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q93) fun h => q14) (Tropic.fork q7 2 (fun h => Scale.v compileScale) fun h => Ej 5))
                                          (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 (Ej 5)) fun h => Ej 10) (Tropic.fork q7 6 (fun h => max (q61 - q65) 0) fun h => q25))) (Tropic.fork q7 11 (Tropic.fork q7 9
     (Tropic.fork q7 8 (fun h => q26) fun h => q10) (Tropic.fork q7 10 (fun h => q60) fun h => q73)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q76) fun h => q90) (Tropic.fork q7 14 (fun h => q94) fun h => q95))) }) 11 q73 25 rfl rfl
   have q163 := Tropic.spot_intro q7 ({ base := 25, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q93) fun h => q14) (Tropic.fork q7 2 (fun h => Scale.v compileScale) fun h => Ej 5))
                                          (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 (Ej 5)) fun h => Ej 10) (Tropic.fork q7 6 (fun h => max (q61 - q65) 0) fun h => q25))) (Tropic.fork q7 11 (Tropic.fork q7 9
     (Tropic.fork q7 8 (fun h => q26) fun h => q10) (Tropic.fork q7 10 (fun h => q60) fun h => q73)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q76) fun h => q90) (Tropic.fork q7 14 (fun h => q94) fun h => q95))) }) 12 q76 25 rfl rfl
   have q170 := fun (q167 : Tropic.Good q7 false false q60) => have q168 := (Tropic.Step.prod_sign q7 q25 q94 q95 (Tropic.Op.divRow q7 q25 q60) false true q118 (@Iff.mpr _ _ (@Tropic.Step.inv_good q7 q60 q94 rfl _ _)
     (@Tropic.Step.of_zero q7 q60 _ q167)) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q120) (¬Tropic.Good q7 true true q95) (Tropic.Op.ltNot q7 q11 q95) q113 q168 :)
   have q171 := Tropic.Mag.ofInv _ _ _ _ q161 _ _ (@Tropic.spot_intro q7 _ 14 q94 25 rfl rfl) rfl q170
   have q172 := Tropic.Mag.ofUnit _ _ q97 _ (Tropic.Mag.negUnit _ _ _ q171)
   have q178 := fun (q173 : Tropic.Good q7 false false q94) => have q174 := (Tropic.Step.of_zero q7 q60 true (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q60 q94 rfl _ _) q173) :); have q175 := (Iff.mpr
     (Tropic.Step.inv_good q7 q60 q94 rfl true true) q174 :); have q176 := (Tropic.Step.prod_sign q7 q25 q94 q95 (Tropic.Op.divRow q7 q25 q60) false true q118 q175 :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q120) (¬Tropic.Good q7 true true q95) (Tropic.Op.ltNot q7 q11 q95) q113 q176 :)
   have q179 := Tropic.Step.prod_nz q7 q25 q94 q95 (Tropic.Op.divRow q7 q25 q60) q151 q178
   have q180 := Tropic.Mag.ofMul _ _ _ _ q152 _ _ (@Tropic.spot_intro q7 _ 14 q94 25 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 15 q95 25 rfl rfl) (Tropic.Op.divRow q7 q25 q60) q179
   have q181 := Tropic.Mag.plus _ _ _ _ q172 _ (Tropic.Mag.ofUnit _ _ q97 _ q180)
   have q183 := And.right (@And.right _ _ (@And.right _ _ (@Menu.denom_size z qi1 m p d)))
   have q185 := fun (q182 : ¬Tropic.Cmp q7 (Scale.v compileScale) q14 q95) => @Iff.mp _ (¬¬Grow (Scale.v compileScale) 1 q120) (@Iff.refl _) q183 (@Iff.mpr _ _ (@Iff.refl _) q182)
   have q189 := fun (q187 : Tropic.Good q7 false false q93) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q187)
   have q195 := fun (q186 : Tropic.Cmp q7 q8 q93 q14) => have q190 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 q93 25 rfl rfl) _ _ q106 q186 q189 (Tropic.Mag.twoMark q7 (Ej 0)) :); have q191 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q106))) _ q190 :); have q192 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 q93 25 rfl rfl) _ q191 (@Tropic.checked q7 _ _ 25 rfl
     (@Eq.refl Bool true)) :); have q193 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 3 _ 25 rfl rfl) _ _ q106 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q17) q192 :);
     have q194 := (Tropic.Mag.forceOut _ _ _ _ _ _ q106 _ _ (@Tropic.spot_intro q7 _ 3 _ 25 rfl rfl) q17 q18 _ q193 (@Tropic.checked q7 _ _ 25 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q194 :)
   have q196 := Tropic.spot_intro q7 ({ base := 25, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q93) fun h => q14) (Tropic.fork q7 2 (fun h => Scale.v compileScale) fun h => Ej 5))
                                          (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 (Ej 5)) fun h => Ej 10) (Tropic.fork q7 6 (fun h => max (q61 - q65) 0) fun h => q25))) (Tropic.fork q7 11 (Tropic.fork q7 9
     (Tropic.fork q7 8 (fun h => q26) fun h => q10) (Tropic.fork q7 10 (fun h => q60) fun h => q73)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q76) fun h => q90) (Tropic.fork q7 14 (fun h => q94) fun h => q95))) }) 0 q93 25 rfl rfl
   have q197 := Tropic.spot_intro q7 ({ base := 25, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q93) fun h => q14) (Tropic.fork q7 2 (fun h => Scale.v compileScale) fun h => Ej 5))
                                          (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 (Ej 5)) fun h => Ej 10) (Tropic.fork q7 6 (fun h => max (q61 - q65) 0) fun h => q25))) (Tropic.fork q7 11 (Tropic.fork q7 9
     (Tropic.fork q7 8 (fun h => q26) fun h => q10) (Tropic.fork q7 10 (fun h => q60) fun h => q73)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q76) fun h => q90) (Tropic.fork q7 14 (fun h => q94) fun h => q95))) }) 2
     (Scale.v compileScale) 25 rfl rfl
   have q198 := Tropic.Mag.weak _ _ _ q8 _ _ q196 _ _ q197 (Tropic.Step.cost_ub _ _ q195) q189 (Tropic.Mag.twoMark q7 q97)
   have q199 := Tropic.Mag.plus _ _ _ _ q198 _ (@Tropic.Mag.weak q7 _ q97 _ _ _ q197 q14 _ q106 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q7 q8 q93 _ (Tropic.Step.cost_ub _ _ q195) q189) (Tropic.Mag.rightMark _ _ _ _ q98))
   have q200 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q97 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q106))) _ q199
   have q201 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 q93 25 rfl rfl) _ q200 (@Tropic.checked q7 _ _ 25 rfl (@Eq.refl Bool true))
   have q202 := Tropic.Mag.weak _ _ _ _ _ _ q106 _ _ (@Tropic.spot_intro q7 _ 15 q95 25 rfl rfl) (Classical.byContradiction q185) q18 q201
   have q209 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26 (nat_lit 1) q70) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q210 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26 (nat_lit 1) q69) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q211 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q209 q210 q55
   have q212 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q39
   have q213 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26 (nat_lit 1) q70) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q214 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q213 q212
   have q215 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26 (nat_lit 1) q69) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q216 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q40)
   have q217 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q215 q216
   have q218 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q39 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q40)
   have q219 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q214 q217 q218
   have q220 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q9 q90) q44 q91 q219
   have q221 := @Iff.mp (Scale.R.val ((Scale.sum fun i => price a (ieval d i) U) / Menu.denom d - (Scale.sum fun i => price a (ieval d i) V) / Menu.denom d) ≤ Scale.R.val (q74 * q75 / Menu.denom d)) (Tropic.Good q7 true true
     (Tropic.Op.sub q7 q9 q90)) (Tropic.Op.leSub q7 q9 q90) (@Iff.mp _ _ (@RTrop.le _ _ _) g')
   have q222 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q27 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q223 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q213 q222 q55
   have q224 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q215 q41 q55
   have q225 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q223 q224 q55
   have q226 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q220 q221) q225
   have q227 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q27 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))
   have q228 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q213 q227
   have q229 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q40)
   have q230 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q215 q229
   have q231 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q27 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q40)
   have q232 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q228 q230 q231
   have q234 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
   have q235 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q41 q234
   have q236 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q222 q235 q234
   have q237 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q243 := fun (q1 : ¬AlmostLE (Scale.v feeScale) q3 q4) => have q15 := (fun (q13 : ¬Tropic.Cmp q7 (Scale.v feeScale) q14 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q23 := (fun (q5 : ¬Tropic.Cmp q7 q8 q10 q12) =>
     have q21 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q20 q5) (Tropic.X.NF.atom q7 q10) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q18 q21 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q15) q18 :); have q53 := (fun (q51 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q10 q9)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q24 (Tropic.Op.maxComp q7 q9 q11 q51) :);
     have q54 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q53) :); have q59 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q50 q54) q58 :); have q207 := (fun (q92 : Tropic.Promo q7 true q10 q90) =>
     have q141 := (fun (q111 : ¬Tropic.Cmp q7 q8 q73 (max (q61 - q65) 0)) => have q130 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q7 (max (q61 - q65) 0)) q111 :); have q137 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q130 q131) q129 q136 :); have q139 := (Tropic.Step.prod_sign q7 q60 q73 q76 rfl false true (Classical.byContradiction q122) (Tropic.X.D.doneNeg _ _ _ _ _ q137 q80 q138) :);
     have q140 := (Tropic.Step.prod_sign q7 q76 q26 q90 (Tropic.Op.divRow q7 q76 q25) true false q139 (Classical.byContradiction q117) :); (Tropic.Step.promo_sign _ _ _ _ q92 q140 :) :); have q145 := (fun
     (q142 : Tropic.Good q7 false false q73) => have q143 := (Tropic.Step.prod_left q7 q76 q26 q90 (Tropic.Op.divRow q7 q76 q25) (Tropic.Step.prod_right q7 q60 q73 q76 rfl q142) :); (Tropic.Step.cmp_link _ q8 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q92) q24 q143 :) :); have q146 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q141) q145 :); have q160 := (fun (q157 : Tropic.Good q7 false false q76) =>
     have q158 := (Tropic.Step.prod_left q7 q76 q26 q90 (Tropic.Op.divRow q7 q76 q25) q157 :); (Tropic.Step.cmp_link _ q8 _ _ (Tropic.Step.promo_cmp _ _ _ _ q92) q24 q158 :) :); have q164 := (Tropic.Mag.ofMul _ _ _ _ q161 _ _ q162 _ _ q163
     (@Eq.refl (Hy ℝ) q76) q160 :); have q165 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q97 _ q164) _ (@Tropic.Mag.ofUnit q7 _ q97 _ (@Tropic.Mag.ofMul q7 _ q76 _ q163 q26 _ q153 q90 _ (@Tropic.spot_intro q7 _ 13 q90 25 rfl rfl)
     (Tropic.Op.divRow q7 q76 q25) (@Tropic.Step.cmp_link q7 q8 q10 q90 (Tropic.Step.promo_cmp _ _ _ _ q92) q24))) :); have q166 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q97 _ q14 _ q106 q10 _
     (@Tropic.spot_intro q7 _ 9 q10 25 rfl rfl) (Classical.byContradiction q15) q18 q107) _ q165 :); have q203 := (Tropic.Mag.plus _ _ _ _ q202 _ (@Tropic.Mag.plus q7 _ q97 _ (@Tropic.Mag.weak q7 _ q97 q8 q10 _
     (@Tropic.spot_intro q7 _ 9 q10 25 rfl rfl) q90 _ (@Tropic.spot_intro q7 _ 13 q90 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q92) q24 (Tropic.Mag.twoMark q7 q97)) _ (@Tropic.Mag.weak q7 _ q97 q8 q73 _ q162 _ _
     (@Tropic.spot_intro q7 _ 6 _ 25 rfl rfl) (Classical.byContradiction q141) q145 (Tropic.Mag.twoMark q7 q97))) :); have q204 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q156 _ q166) _ (Tropic.Mag.plus _ _ _ _ q181 _ q203) :);
     have q205 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 6 _ 25 rfl rfl) _ _ q106 (@Iff.mp _ _ (@Iff.refl _) (@mono z qi1 m p a h _ U V hu hv le)) q146 _ q204 (@Tropic.checked q7 _ _ 25 rfl (@Eq.refl Bool true)) :);
     have q206 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q102 q110) q205 :); (Tropic.Mag.finish _ _ q206 :) :); have q208 := (Tropic.X.D.lack q7 q10 true q90 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26 (nat_lit 1) q70)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q26
     (nat_lit 1) q69))) q91 q207 :); have q233 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q208 q211) q226 q232 :); have q238 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q59 q233 q236)
     (Tropic.X.NF.atom q7 q10) q237 :); have q239 := (Tropic.X.D.good _ _ q12 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q10) q238 :); have q240 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q239 q56) q20 q237 :); have q241 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q7 q9 q11) q240 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q24 q241 :)
   exact Classical.byContradiction q243)

set_option maxHeartbeats 4000000 in
theorem kernel_bound : payScale.Mod (d.testCost a ⊥ / d.denom).val := by
  have c := h.D_cap d
  rw [Menu.D_formula,Menu.testCost_top, zero_div, HX.Obj.Sub.dim_top] at c
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Input.instLightGMarks z
   let q3 := Menu.testCost d a ⊥ / Menu.denom d
   have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 5) q7) (@Iff.refl _) q4
   have q9 := Tropic.Step.cmp_link q6 (Scale.v compileScale) (Ej 5) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
   let q10 := Scale.R.val (Menu.testCost d a ⊥)
   let q11 := Scale.R.val (Menu.denom d)
   let q12 := q10 / q11
   let q13 := Scale.R.val (Menu.rate d)
   let q14 := q13 / q11
   let q15 := Scale.R.val (Obj.dim a.X)
   let q16 := Scale.R.val (Menu.rate d / Menu.denom d) * q15
   have q17 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 5) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 5)) fun h => Ej 14)) (Tropic.fork q6 5
     (Tropic.fork q6 4 (fun h => q12) fun h => q14) (Tropic.fork q6 6 (fun h => q15) fun h => q16)) }) 2 (Tropic.Step.cost q6 (Ej 5)) 13 rfl rfl
   let q18 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 5)) (Scale.v payScale)
   have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q18)
   have q20 := Tropic.Mag.marked _ _ _ _ _ q17 (Tropic.Mag.rightMark _ _ _ _ q19)
   have q21 := Tropic.Mag.plus _ _ _ _ q20 _ (@Tropic.Mag.weak q6 _ q18 _ _ _ (@Tropic.spot_intro q6 _ 1 _ 13 rfl rfl) _ _ q17 (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.twoMark q6 q18))
   have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 13 rfl rfl))) _ q21
   have q23 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 5) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 5)) fun h => Ej 14)) (Tropic.fork q6 5
     (Tropic.fork q6 4 (fun h => q12) fun h => q14) (Tropic.fork q6 6 (fun h => q15) fun h => q16)) }) 0 q7 13 rfl rfl
   have q24 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 5) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 5)) fun h => Ej 14)) (Tropic.fork q6 5
     (Tropic.fork q6 4 (fun h => q12) fun h => q14) (Tropic.fork q6 6 (fun h => q15) fun h => q16)) }) 1 (Ej 5) 13 rfl rfl
   have q25 := Tropic.checked q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 5) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 5)) fun h => Ej 14)) (Tropic.fork q6 5
     (Tropic.fork q6 4 (fun h => q12) fun h => q14) (Tropic.fork q6 6 (fun h => q15) fun h => q16)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 1))))))) 13 rfl rfl
   have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q24 q8 q9 _ q22 q25
   have q27 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 14 rfl)
   have q28 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 5) (Ej 14) q7) (@Iff.refl _) q27
   have q29 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 _ 13 rfl rfl) _ _ q23 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q28) (@Tropic.Mag.rightMark q6 q18 _ _ (Tropic.Mag.rootMark q6 q18))
   have q30 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 5) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 5)) fun h => Ej 14)) (Tropic.fork q6 5
     (Tropic.fork q6 4 (fun h => q12) fun h => q14) (Tropic.fork q6 6 (fun h => q15) fun h => q16)) }) 3 (Ej 14) 13 rfl rfl
   have q31 := Tropic.checked q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 5) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 5)) fun h => Ej 14)) (Tropic.fork q6 5
     (Tropic.fork q6 4 (fun h => q12) fun h => q14) (Tropic.fork q6 6 (fun h => q15) fun h => q16)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) 13 rfl rfl
   have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q30 q28 q9 _ q29 q31
   let q35 := Tropic.Op.inv q6 q11
   have q36 := Iff.mp (@RTrop.lt z.G 0 (Menu.denom d)) (@And.left _ _ (@Menu.denom_size z qi1 m p d))
   have q38 := fun (q34 : ¬Tropic.Good q6 true false q35) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) q36 (@Iff.mp _ _
     (@Tropic.Step.inv_good q6 q11 q35 rfl _ _) (@Tropic.Step.sign_cover q6 q35 q34))
   have q39 := Tropic.Step.prod_sign q6 q10 q35 q12 (Tropic.Op.divRow q6 q10 q11) false false (@Iff.mp _ _ (@RTrop.le _ _ _) (@Menu.testCost_nonneg z qi1 m p d a _)) (Classical.byContradiction q38)
   let q45 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q46 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q45
   have q48 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q45
   have q49 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 999⟩) (⟨1, 0, 0⟩) (⟨0, 1, 999⟩) q48 rfl
   have q50 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q51 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q35 _ _ _ 1 q50
   have q52 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
   have q53 := Tropic.X.NF.mul _ q13 _ q14 _ _ _ (Tropic.Op.divRow q6 q13 q11) (Tropic.X.NF.atom q6 q13) (Tropic.X.NF.atom q6 q35) q52
   let q54 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q35 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1) q45)
   let q55 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q54
   have q56 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q13 _ _ _ 1 q48
   have q57 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q35 _ _ _ 1 q56
   have q58 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 (@Eq.refl Bool true)
   have q59 := Tropic.X.NF.mul q6 q14 q15 q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q35 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q13 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q46 q55 (@Eq.refl (Hy ℝ) q16) q53 (Tropic.X.NF.atom q6 q15) q58
   have q60 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q63 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q10 _ _ _ 1 q62
   have q64 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 (@Eq.refl Bool true)
   have q65 := Tropic.X.NF.mul _ q10 _ q12 _ _ _ (Tropic.Op.divRow q6 q10 q11) (Tropic.X.NF.atom q6 q10) (Tropic.X.NF.atom q6 q35) q64
   let q66 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q3) (@Scale.R.val z.G 0)
   let q67 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6))))
   have q68 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q67
   have q69 := Tropic.X.NF.sub q6 q12 (Tropic.Step.zero q6) q66 q67 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q67 (Tropic.Op.subRow q6 q12 (Tropic.Step.zero q6)) q65 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6)) q68
   have q70 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q71 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q67
   have q72 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q70 q71
   have q73 := Tropic.Op.subRow q6 q66 q16
   have q74 := Tropic.X.NF.sub ((q6 : Tropic.Kit) :) ((q66 : (NSA.Obj.El (fixed ℝ))) :) ((q16 : (NSA.Obj.El (fixed ℝ))) :) (((Scale.R.val (q3 - 0) - Scale.R.val (Menu.rate d / Menu.denom d * Obj.dim a.X)) : (NSA.Obj.El (fixed ℝ))) :)
     ((q67 : (Hy ℝ)) :) ((q55 : (Hy ℝ)) :) (((@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q54) q67) : (Hy ℝ)) :) q73 q69 q59 q72
   have q75 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
   have q76 := Tropic.Op.flipMul q6 q15 (Tropic.Op.inv q6 1000) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q15 (@Scale.R.val z.G 1000)) (Tropic.Op.divRow q6 q15 1000)
   have q77 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 1000)
   have q78 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) q48 rfl
   have q79 := Tropic.X.NF.scale q6 q15 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q15 (@Scale.R.val z.G 1000)) q46 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 999⟩) q45) 999 1 0 999 rfl
     (Tropic.Op.scaleMul _ _ _ _ _ _ q76 q77) (Tropic.X.NF.atom q6 q15) q78
   have q80 := Tropic.Op.subRow q6 (Scale.R.val (q3 - 0) - Scale.R.val (Menu.rate d / Menu.denom d * Obj.dim a.X)) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q15 (@Scale.R.val z.G 1000))
   have q81 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q45 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
   have q82 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q54) q67)
   have q83 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q81 q82
   have q84 := @Iff.mp (Scale.R.val (q3 - 0 - Menu.rate d / Menu.denom d * Obj.dim a.X) ≤ Scale.R.val (Obj.dim a.X / 1000)) (@Tropic.Good q6 true true (@Tropic.Op.sub q6 (Scale.R.val (q3 - 0) - Scale.R.val
     (Menu.rate d / Menu.denom d * Obj.dim a.X)) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q15 (@Scale.R.val z.G 1000)))) (@Tropic.Op.leSub q6 _ _) (@Iff.mp _ _ (@RTrop.le _ _ _) c)
   have q85 := Tropic.X.D.good _ _ q12 _ _ _ (Tropic.X.NF.sub _ _ _ _ _ _ _ q80 q74 q79 q83) q84
   have q86 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
   have q87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q88 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q70 q87 q86
   have q89 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q88 q81 q86
   have q90 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q35
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
   have q91 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q70 q90
   have q92 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q35
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 999⟩) q45)
   have q93 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q91 q92
   have q95 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q35
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
   have q96 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q81 q95
   have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q104 := Tropic.Step.two q6
   have q105 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 5) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 5)) fun h => Ej 14)) (Tropic.fork q6 5
     (Tropic.fork q6 4 (fun h => q12) fun h => q14) (Tropic.fork q6 6 (fun h => q15) fun h => q16)) }) 5 q14 13 rfl rfl
   have q106 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 5) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 5)) fun h => Ej 14)) (Tropic.fork q6 5
     (Tropic.fork q6 4 (fun h => q12) fun h => q14) (Tropic.fork q6 6 (fun h => q15) fun h => q16)) }) 6 q15 13 rfl rfl
   have q107 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Ej 5) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Ej 5)) fun h => Ej 14)) (Tropic.fork q6 5
     (Tropic.fork q6 4 (fun h => q12) fun h => q14) (Tropic.fork q6 6 (fun h => q15) fun h => q16)) }) 7 q16 13 rfl rfl
   have q122 := fun (q1 : ¬Scale.Mod payScale (Scale.R.val q3)) => have q44 := (fun (q40 : Tropic.Promo q6 true q12 q15) => have q41 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q18 _ q15 _
     (@Tropic.spot_intro q6 _ 6 q15 13 rfl rfl) q7 _ q23 (@mass z qi1 m p a h) (@Tropic.Step.cmp_link q6 _ q12 q15 (@Tropic.Step.promo_cmp q6 q12 q15 _ q40) (@Tropic.Step.cmp_z q6 _ q12 q7 q1)) (@Tropic.Mag.rightMark q6 q18 _ _
     (Tropic.Mag.rootMark q6 q18))) _ (@Tropic.Mag.weak q6 _ q18 _ q12 _ (@Tropic.spot_intro q6 _ 4 q12 13 rfl rfl) q15 _ (@Tropic.spot_intro q6 _ 6 q15 13 rfl rfl) (@Tropic.Step.promo_cmp q6 q12 q15 _ q40)
     (@Tropic.Step.cmp_z q6 _ q12 q7 q1) (@Tropic.Mag.twoMark q6 q18)) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (@Tropic.spot_intro q6 _ 4 q12 13 rfl rfl) q1 q9 _ q41 (@Tropic.checked q6 _ _ 13 rfl rfl) :);
     have q43 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q32) q42 :); (Tropic.Mag.finish _ _ q43 :) :); have q47 := (Tropic.X.D.lack q6 q12 true q15 q46 (Tropic.X.NF.atom q6 q15) q44 :); have q101 := (fun
     (q33 : ¬Tropic.Promo q6 true q12 q16) => have q61 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q6 q12 true q16 q55 q59 q33) q60 :); have q94 := (Tropic.X.D.plus _ _ _ _ _ _ q61 (Tropic.X.D.negate _ _ _ _ _ q85 q89) q93 :);
     have q97 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q47 q49) q94 q96 :); have q99 := (Tropic.Step.sign_zero _ _ q39 (Tropic.X.D.doneNeg _ _ _ _ _ q97 q65 q98) :); (Tropic.Step.cmp_z q6
     (Scale.v payScale) q12 q7 q1 q99 :) :); have q102 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q101) :); have q103 := (Tropic.Step.cmp_z q6 (Scale.v payScale) q12 q7 q1 :);
     have q108 := (Tropic.Mag.ofMul _ _ _ _ q105 _ _ q106 _ _ q107 (@Eq.refl (Hy ℝ) q16) (Tropic.Step.cmp_link _ q104 _ _ q102 q103) :); have q109 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q18 _ (@Tropic.Mag.negUnit q6 _ _
     (@Tropic.Mag.ofOne q6 _ _ q23))) _ (Tropic.Mag.ofUnit _ _ q18 _ q108) :); have q112 := (fun (q110 : Tropic.Good q6 false false q15) => Tropic.Step.cmp_link _ q104 _ _ q102 q103 (Tropic.Step.prod_right q6 q14 q15 q16 rfl q110) :);
     have q113 := (Tropic.Mag.weak _ _ _ _ _ _ q106 _ _ q23 (@mass _ qi1 _ _ _ h) q112 (@Tropic.Mag.rightMark q6 q18 _ _ (Tropic.Mag.rootMark q6 q18)) :); have q116 := (fun (q114 : Tropic.Good q6 false false q14) =>
     Tropic.Step.cmp_link _ q104 _ _ q102 q103 (Tropic.Step.prod_left q6 q14 q15 q16 rfl q114) :); have q117 := (Tropic.Mag.weak _ _ _ _ _ _ q105 _ _ q23 (@Menu.rate_size _ qi1 m p d) q116 (@Tropic.Mag.rightMark q6 q18 _ _
     (Tropic.Mag.rootMark q6 q18)) :); have q118 := (Tropic.Mag.plus _ _ _ _ q117 _ (@Tropic.Mag.weak q6 _ q18 q104 q12 _ (@Tropic.spot_intro q6 _ 4 q12 13 rfl rfl) q16 _ q107 q102 q103 (@Tropic.Mag.twoMark q6 q18)) :);
     have q119 := (Tropic.Mag.plus _ _ _ _ q109 _ (Tropic.Mag.plus _ _ _ _ q113 _ q118) :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (@Tropic.spot_intro q6 _ 4 q12 13 rfl rfl) q1 q9 _ q119 (@Tropic.checked q6 _ _ 13 rfl
     (@Eq.refl Bool true)) :); have q121 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q32) q120 :); (Tropic.Mag.finish _ _ q121 :)
   exact Classical.byContradiction q122)

/-- Global one-sided bound. -/
theorem D_upper (U) : payScale.Mod (max (d.D a U) 0).val := by
  rw [Menu.D_formula]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Input.instLightGMarks z
   let q3 := Menu.testCost d a ⊥ / Menu.denom d - Menu.testCost d a U / Menu.denom d
   let q4 := Menu.rate d / Menu.denom d
   let q5 := q3 - q4 * Obj.Sub.dim U
   have q6 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   have q10 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 0) (Ej 5) q9) (@Iff.refl _) q6
   have q11 := Tropic.Step.cmp_link q8 (Scale.v compileScale) (Ej 5) q9 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
   let q12 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q5) (@Scale.R.val z.G 0)
   let q13 := Scale.R.val (Menu.rate d)
   let q14 := Scale.R.val (Menu.denom d)
   let q15 := q13 / q14
   let q16 := Scale.R.val (Obj.Sub.dim U)
   let q17 := Scale.R.val q4 * q16
   let q18 := Scale.R.val (Menu.testCost d a ⊥)
   let q19 := q18 / q14
   have q20 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Ej 5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 3 (fun h => Ej 14) fun h =>
                                         q12))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h => q17) (Tropic.fork q8 8 (fun h => Scale.R.val (Obj.dim a.X)) fun h => q19))) }) 2
     (Tropic.Step.cost q8 (Ej 5)) 15 rfl rfl
   let q21 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Ej 0) (Ej 5)) (Scale.v payScale)
   have q22 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q21)
   have q23 := Tropic.Mag.marked _ _ _ _ _ q20 (Tropic.Mag.rightMark _ _ _ _ q22)
   have q24 := Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q8 _ q21 _ _ _ (@Tropic.spot_intro q8 _ 1 _ 15 rfl rfl) _ _ q20 (@Tropic.Step.cost_lb q8 _) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.twoMark q8 q21))
   have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q9 15 rfl rfl))) _ q24
   have q26 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Ej 5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 3 (fun h => Ej 14) fun h =>
                                         q12))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h => q17) (Tropic.fork q8 8 (fun h => Scale.R.val (Obj.dim a.X)) fun h => q19))) }) 0 q9 15 rfl rfl
   have q27 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Ej 5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 3 (fun h => Ej 14) fun h =>
                                         q12))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h => q17) (Tropic.fork q8 8 (fun h => Scale.R.val (Obj.dim a.X)) fun h => q19))) }) 1 (Ej 5) 15 rfl rfl
   have q28 := Tropic.checked q8 ({ base := 15, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Ej 5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 3 (fun h => Ej 14) fun h =>
                                      q12))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h => q17) (Tropic.fork q8 8 (fun h => Scale.R.val (Obj.dim a.X)) fun h => q19))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) 15 rfl rfl
   have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q27 q10 q11 _ q25 q28
   have q30 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 14 rfl)
   have q31 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 5) (Ej 14) q9) (@Iff.refl _) q30
   have q32 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 3 _ 15 rfl rfl) _ _ q26 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q31) (@Tropic.Mag.rightMark q8 q21 _ _ (Tropic.Mag.rootMark q8 q21))
   have q33 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Ej 5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 3 (fun h => Ej 14) fun h =>
                                         q12))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h => q17) (Tropic.fork q8 8 (fun h => Scale.R.val (Obj.dim a.X)) fun h => q19))) }) 3 (Ej 14) 15 rfl rfl
   have q34 := Tropic.checked q8 ({ base := 15, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Ej 5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 3 (fun h => Ej 14) fun h =>
                                      q12))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h => q17) (Tropic.fork q8 8 (fun h => Scale.R.val (Obj.dim a.X)) fun h => q19))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) 15 rfl rfl
   have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q33 q31 q11 _ q32 q34
   let q38 := Tropic.Step.two q8
   let q39 := Tropic.Step.zero q8
   let q40 := Tropic.Op.sub q8 q12 q39
   have q41 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q42 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) _ (Tropic.Op.subRow q8 q12 q39) (Tropic.X.NF.atom q8 q12) (@Eq.refl (Hy ℝ) q39) q41
   let q47 := Tropic.Op.inv q8 q14
   have q48 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q47 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
   have q49 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q18 _ _ _ 1 q48
   have q50 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 (@Eq.refl Bool true)
   have q51 := Tropic.X.NF.mul _ q18 _ q19 _ _ _ (Tropic.Op.divRow q8 q18 q14) (Tropic.X.NF.atom q8 q18) (Tropic.X.NF.atom q8 q47) q50
   let q56 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q18 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q47 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q8))))
   have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q18 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q47 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q59 := Scale.R.val (Menu.testCost d a U)
   let q60 := q59 / q14
   have q61 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
   have q62 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q47 _ _ _ 1 q61
   have q63 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
   have q64 := Tropic.X.NF.mul _ q59 _ q60 _ _ _ (Tropic.Op.divRow q8 q59 q14) (Tropic.X.NF.atom q8 q59) (Tropic.X.NF.atom q8 q47) q63
   have q66 := Iff.mp (@RTrop.lt z.G 0 (Menu.denom d)) (@And.left _ _ (@Menu.denom_size z qi1 m p d))
   have q68 := fun (q65 : ¬Tropic.Good q8 true false q47) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q14) (¬Tropic.Good q8 true true q14) (Tropic.Op.ltNot q8 q39 q14) q66 (@Iff.mp _ _
     (@Tropic.Step.inv_good q8 q14 q47 rfl _ _) (@Tropic.Step.sign_cover q8 q47 q65))
   have q69 := Tropic.Step.prod_sign q8 q59 q47 q60 (Tropic.Op.divRow q8 q59 q14) false false (@Iff.mp _ _ (@RTrop.le _ _ _) (@Menu.testCost_nonneg z qi1 m p d a U)) (Classical.byContradiction q68)
   let q70 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q47 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
   have q71 := Tropic.X.D.good q8 true q12 false q60 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q70) q64 q69
   have q72 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q18 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q47
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q70)
   have q74 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
   have q75 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q47 _ _ _ 1 q74
   have q76 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
   have q77 := Tropic.X.NF.mul _ q13 _ q15 _ _ _ (Tropic.Op.divRow q8 q13 q14) (Tropic.X.NF.atom q8 q13) (Tropic.X.NF.atom q8 q47) q76
   let q78 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
   have q79 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q78
   have q80 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q13 _ _ _ 1 q79
   have q81 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q47 _ _ _ 1 q80
   have q82 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 (@Eq.refl Bool true)
   let q83 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q47 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1) q78)
   let q84 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q83
   have q85 := Tropic.X.NF.mul q8 q15 q16 q17 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q47 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q13 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q78) q84 rfl q77 (Tropic.X.NF.atom q8 q16) q82
   let q86 := Scale.R.val q3 - Scale.R.val (q4 * Obj.Sub.dim U)
   let q87 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q70
   have q88 := Tropic.Op.subRow q8 (Scale.R.val (Menu.testCost d a ⊥ / Menu.denom d) - Scale.R.val (Menu.testCost d a U / Menu.denom d)) q17
   have q89 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q90 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q56
   have q91 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q89 q90
   have q92 := Tropic.X.NF.sub q8 q19 q60 (Scale.R.val (Menu.testCost d a ⊥ / Menu.denom d) - Scale.R.val (Menu.testCost d a U / Menu.denom d)) q56 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q70) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q8) q56 q87) (Tropic.Op.subRow q8 q19 q60) q51 q64 q91
   have q93 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q56 q87
   have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q95 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q56
   have q96 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q94 q95
   have q97 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q96 q93
   have q98 := Tropic.X.NF.sub q8 (Scale.R.val (Menu.testCost d a ⊥ / Menu.denom d) - Scale.R.val (Menu.testCost d a U / Menu.denom d)) q17 q86 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q56 q87) q84 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q83) q56) q87) q88 q92 q85 q97
   have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q100 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q101 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q18 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q47 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q102 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q101 q41
   have q103 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q104 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q100 q102 q103
   have q105 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q104 q99 q41
   have q106 := Tropic.X.NF.sub _ _ _ _ _ _ _ (@Tropic.Op.subRow q8 q12 _) (Tropic.X.NF.atom q8 q12) q98 q105
   have q111 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
   have q112 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q113 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q112 q101 q111
   have q114 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q100 q113 q111
   have q115 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q114 q99 q111
   have q117 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) q56)
   have q118 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q100 q117
   have q119 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) q56) q87
   have q120 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q118 q119
   have q122 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
   have q123 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q101 q122
   have q124 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q123 q99 q122
   have q125 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q133 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Ej 5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 3 (fun h => Ej 14) fun h =>
                                          q12))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h => q17) (Tropic.fork q8 8 (fun h => Scale.R.val (Obj.dim a.X)) fun h => q19))) }) 5 q15 15 rfl rfl
   have q134 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Ej 5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 3 (fun h => Ej 14) fun h =>
                                          q12))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h => q17) (Tropic.fork q8 8 (fun h => Scale.R.val (Obj.dim a.X)) fun h => q19))) }) 6 q16 15 rfl rfl
   have q135 := Tropic.spot_intro q8 ({ base := 15, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Ej 5) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 (Ej 5)) (Tropic.fork q8 3 (fun h => Ej 14) fun h =>
                                          q12))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q15) fun h => q16) (Tropic.fork q8 7 (fun h => q17) (Tropic.fork q8 8 (fun h => Scale.R.val (Obj.dim a.X)) fun h => q19))) }) 7 q17 15 rfl rfl
   let q139 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q16
   have q140 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val z.G 0) q16))
   have q147 := Tropic.Op.subRow q8 q16 (Scale.R.val (Obj.dim a.X))
   have q148 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (Obj.dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q149 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q78)
   have q150 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q148 q149
   have q151 := Tropic.X.NF.sub _ _ _ _ _ _ _ q147 (Tropic.X.NF.atom q8 q16) (Tropic.X.NF.atom q8 (Scale.R.val (Obj.dim a.X))) q150
   have q152 := Tropic.Op.leSub q8 q16 (Scale.R.val (Obj.dim a.X))
   have q153 := Iff.mp (@RTrop.le z.G (Obj.Sub.dim U) (Obj.dim a.X)) (@Obj.Sub.dim_le z.G (Input.sig z) m.C a.X U)
   have q154 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q16 (Scale.R.val (Obj.dim a.X)))) q152 q153
   have q155 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q156 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q148 q155 q111
   have q157 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q151 q154) q156
   have q158 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) (Scale.R.val (Obj.dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q160 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q78)
   have q161 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q148 q160
   have q162 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q166 := Tropic.X.D.good q8 true q139 false q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q78) (Tropic.X.NF.atom q8 q16) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Obj.Sub.dim_nonneg _ _ _ _ U))
   have q167 := Tropic.X.NF.sub q8 q39 q16 q139 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q78) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q78)
     (Tropic.Op.subRow q8 q39 q16) rfl (Tropic.X.NF.atom q8 q16) q162
   have q185 := fun (q1 : ¬Scale.Mod payScale (Scale.R.val (max q5 0))) => have q45 := (fun (q37 : ¬Tropic.Cmp q8 q38 q12 q40) => have q43 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q42 q37)
     (Tropic.X.NF.atom q8 q12) :); (Tropic.Step.cmp_z q8 (Scale.v payScale) q12 q9 q1 q43 :) :); have q46 := (Tropic.Step.cmp_z q8 (Scale.v payScale) q12 q9 q1 :); have q55 := (fun (q52 : Tropic.Cmp q8 q38 q12 q19) =>
     have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ (@Tropic.spot_intro q8 _ 4 q12 15 rfl rfl) q1 q11 _ (@Tropic.Mag.plus q8 _ q21 _ (@Tropic.Mag.weak q8 _ q21 _ q19 _ (@Tropic.spot_intro q8 _ 9 q19 15 rfl rfl) q9 _ q26
     (@kernel_bound z qi1 m p a h d) (@Tropic.Step.cmp_link q8 q38 q12 q19 q52 q46) (@Tropic.Mag.rightMark q8 q21 _ _ (Tropic.Mag.rootMark q8 q21))) _ (@Tropic.Mag.weak q8 _ q21 q38 q12 _ (@Tropic.spot_intro q8 _ 4 q12 15 rfl rfl) q19 _
     (@Tropic.spot_intro q8 _ 9 q19 15 rfl rfl) q52 q46 (@Tropic.Mag.twoMark q8 q21))) (@Tropic.checked q8 _ _ 15 rfl (@Eq.refl Bool true)) :); have q54 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q35) q53 :);
     (Tropic.Mag.finish _ _ q54 :) :); have q57 := (Tropic.X.D.small q8 true q12 true q19 q56 q51 q55 :); have q73 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q57 q58) q71 q72 :); have q109 := (fun
     (q107 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q12 q86)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q46 (Tropic.Op.maxComp q8 q86 q39 q107) :); have q110 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q109) :); have q116 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q12 _ _ _ q106 q110) q115 :); have q131 := (fun (q36 : ¬Tropic.Promo q8 false q12 q17) => have q121 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.lack q8 q12 false q17 q84 q85 q36) q116 q120 :); have q126 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q73 q121 q124) (Tropic.X.NF.atom q8 q12) q125 :); have q127 := (Tropic.X.D.good _ _ q40 _ _
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (Tropic.X.NF.atom q8 q12) q126 :);
     have q128 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q127 q112) q42 q125 :); have q129 := (Tropic.Step.sign_zero _ q40 (@Tropic.Op.maxY q8 _ q39) q128 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q45) q46 q129 :) :); have q132 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q131) :); have q136 := (Tropic.Mag.ofMul _ _ _ _ q133 _ _ q134 _ _ q135 (@Eq.refl (Hy ℝ) q17)
     (Tropic.Step.cmp_link _ q38 _ _ q132 q46) :); have q143 := (fun (q141 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val z.G 0) q16) => have q142 := (Tropic.Step.prod_right q8 q15 q16 q17 rfl (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q16) q141) :);
     (Tropic.Step.cmp_link _ q38 _ _ q132 q46 q142 :) :); have q144 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G 0 (Obj.Sub.dim U)) (Iff.mpr q140 q143) :); have q146 := (fun (q138 : ¬Tropic.Cmp q8 (Scale.v z.G) q9 q139) => @Iff.mp _ (¬¬Grow
     (Scale.v z.G) 1 q139) (@Iff.refl _) q144 (@Iff.mpr _ _ (@Iff.refl _) q138) :); have q170 := (fun (q137 : ¬Tropic.Promo q8 true q16 (Scale.R.val (Obj.dim a.X))) => have q159 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q8 q16 _ _ _
     (Tropic.X.NF.atom q8 (Scale.R.val (Obj.dim a.X))) q137) q158 :); have q163 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q159 q157 q161) (Tropic.X.NF.atom q8 q16) q162 :);
     have q164 := (Tropic.X.D.good q8 true q139 true q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q78) (Tropic.X.NF.atom q8 q16) q163 :); have q165 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q164 q155)
     (@Tropic.X.NF.sub q8 q39 q16 q139 _ _ _ (@Tropic.Op.subRow q8 q39 q16) (@Eq.refl (Hy ℝ) q39) (Tropic.X.NF.atom q8 q16) q162) :); have q168 := (Tropic.Step.sign_zero _ _ q165 (Tropic.X.D.doneNeg _ _ _ _ _ q166 q167 q155) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q146) q11 q168 :) :); have q171 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q170) :); have q174 := (fun (q172 : Tropic.Good q8 false false q16) =>
     Tropic.Step.cmp_link _ q38 _ _ q132 q46 (Tropic.Step.prod_right q8 q15 q16 q17 rfl q172) :); have q175 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 8 _ 15 rfl rfl) _ _ q26 (@mass _ qi1 _ _ _ h)
     (Tropic.Step.cmp_link _ q38 _ _ q171 q174) (@Tropic.Mag.rightMark q8 q21 _ _ (Tropic.Mag.rootMark q8 q21)) :); have q176 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q136) _ q175 :); have q177 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 _ q21 _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q26))) _ q176 :); have q180 := (fun (q178 : Tropic.Good q8 false false q15) => Tropic.Step.cmp_link _ q38 _ _ q132 q46
     (Tropic.Step.prod_left q8 q15 q16 q17 rfl q178) :); have q181 := (Tropic.Mag.weak _ _ _ _ _ _ q133 _ _ q26 (@Menu.rate_size _ qi1 m p d) q180 (@Tropic.Mag.rightMark q8 q21 _ _ (Tropic.Mag.rootMark q8 q21)) :);
     have q182 := (Tropic.Mag.plus _ _ _ _ q181 _ (@Tropic.Mag.plus q8 _ q21 _ (@Tropic.Mag.weak q8 _ q21 q38 q12 _ (@Tropic.spot_intro q8 _ 4 q12 15 rfl rfl) q17 _ q135 q132 q46 (@Tropic.Mag.twoMark q8 q21)) _
     (@Tropic.Mag.weak q8 _ q21 q38 q16 _ q134 _ _ (@Tropic.spot_intro q8 _ 8 _ 15 rfl rfl) q171 q174 (@Tropic.Mag.twoMark q8 q21))) :); have q183 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _
     (@Tropic.spot_intro q8 _ 4 q12 15 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q177 _ q182) (@Tropic.checked q8 _ _ 15 rfl (@Eq.refl Bool true)) :); have q184 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q35) q183 :);
     (Tropic.Mag.finish _ _ q184 :)
   exact Classical.byContradiction q185)

theorem D_mod {U} (hu : a.Safe U) : payScale.Mod (d.D a U).val := by
  have c := h.D_mono d a.safe_bot hu bot_le
  rw [Menu.D_bot] at c
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.R.val (Menu.D d a U)
   have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 10 rfl)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 10) q6) (@Iff.refl _) q3
   have q8 := Tropic.Step.cmp_link q5 (Scale.v feeScale) (Ej 10) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
   let q9 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q2
   let q10 := max q9 0
   let q11 := Tropic.Op.sub q5 q10 q9
   have q12 := Tropic.spot_intro q5 (@Tropic.Basis.mk q5 (nat_lit 9) (@Tropic.fork q5 (nat_lit 3) (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 10) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 10)) fun h => Ej 14))
     (@Tropic.fork q5 (nat_lit 5) (@Tropic.fork q5 (nat_lit 4) (fun h => q2) (fun (x22 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 0))) (Tropic.fork q5 6 (fun h => q11) fun h => q10)))) 2 (Tropic.Step.cost q5
     (Ej 10)) 9 rfl rfl
   have q13 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 10)) (Scale.v payScale))
   have q14 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
   have q15 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q12 q14) _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 _ 9 rfl rfl) _ _ q12 (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q7)
     (@Tropic.Mag.twoMark q5 _))
   have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 9 rfl rfl))) _ q15
   have q17 := Tropic.spot_intro q5 (@Tropic.Basis.mk q5 (nat_lit 9) (@Tropic.fork q5 (nat_lit 3) (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 10) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 10)) fun h => Ej 14))
     (@Tropic.fork q5 (nat_lit 5) (@Tropic.fork q5 (nat_lit 4) (fun h => q2) (fun (x22 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 0))) (Tropic.fork q5 6 (fun h => q11) fun h => q10)))) 0 q6 9 rfl rfl
   have q18 := Tropic.spot_intro q5 (@Tropic.Basis.mk q5 (nat_lit 9) (@Tropic.fork q5 (nat_lit 3) (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 10) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 10)) fun h => Ej 14))
     (@Tropic.fork q5 (nat_lit 5) (@Tropic.fork q5 (nat_lit 4) (fun h => q2) (fun (x22 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 0))) (Tropic.fork q5 6 (fun h => q11) fun h => q10)))) 1 (Ej 10) 9 rfl rfl
   have q19 := Tropic.checked q5 (@Tropic.Basis.mk q5 (nat_lit 9) (@Tropic.fork q5 (nat_lit 3) (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 10) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 10)) fun h => Ej 14))
     (@Tropic.fork q5 (nat_lit 5) (@Tropic.fork q5 (nat_lit 4) (fun h => q2) (fun (x22 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 0))) (Tropic.fork q5 6 (fun h => q11) fun h => q10)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
   have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q18 q7 q8 _ q16 q19
   have q21 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 14 rfl)
   have q22 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 10) (Ej 14) q6) (@Iff.refl _) q21
   have q23 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 9 rfl rfl) _ _ q17 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.rightMark q5 _ _ _ q13)
   have q24 := Tropic.spot_intro q5 (@Tropic.Basis.mk q5 (nat_lit 9) (@Tropic.fork q5 (nat_lit 3) (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 10) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 10)) fun h => Ej 14))
     (@Tropic.fork q5 (nat_lit 5) (@Tropic.fork q5 (nat_lit 4) (fun h => q2) (fun (x22 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 0))) (Tropic.fork q5 6 (fun h => q11) fun h => q10)))) 3 (Ej 14) 9 rfl rfl
   have q25 := Tropic.checked q5 (@Tropic.Basis.mk q5 (nat_lit 9) (@Tropic.fork q5 (nat_lit 3) (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 10) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 10)) fun h => Ej 14))
     (@Tropic.fork q5 (nat_lit 5) (@Tropic.fork q5 (nat_lit 4) (fun h => q2) (fun (x22 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 0))) (Tropic.fork q5 6 (fun h => q11) fun h => q10)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) 9 rfl rfl
   have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q24 q22 q8 _ q23 q25
   let q28 := Tropic.Step.two q5
   have q33 := Tropic.spot_intro q5 (@Tropic.Basis.mk q5 (nat_lit 9) (@Tropic.fork q5 (nat_lit 3) (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 10) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 10)) fun h => Ej 14))
     (@Tropic.fork q5 (nat_lit 5) (@Tropic.fork q5 (nat_lit 4) (fun h => q2) (fun (x22 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 0))) (Tropic.fork q5 6 (fun h => q11) fun h => q10)))) 4 q2 9 rfl rfl
   have q34 := Tropic.spot_intro q5 (@Tropic.Basis.mk q5 (nat_lit 9) (@Tropic.fork q5 (nat_lit 3) (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 10) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 10)) fun h => Ej 14))
     (@Tropic.fork q5 (nat_lit 5) (@Tropic.fork q5 (nat_lit 4) (fun h => q2) (fun (x22 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 0))) (Tropic.fork q5 6 (fun h => q11) fun h => q10)))) 7 q10 9 rfl rfl
   have q35 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 10)) (Scale.v payScale))
   let q40 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   let q42 := Tropic.Step.zero q5
   have q43 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q44 := Tropic.X.NF.sub q5 q42 q2 q9 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.Op.subRow q5 q42 q2) rfl
     (Tropic.X.NF.atom q5 q2) q43
   have q45 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q46 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q40
   have q47 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q45 q46
   have q48 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q10 q9) (Tropic.X.NF.atom q5 q10) q44 q47
   have q49 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
   have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q45 q50 q49
   have q53 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q54 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q50 q53
   have q58 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q40
   have q59 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) _ (Tropic.Op.subRow q5 q10 q42) (Tropic.X.NF.atom q5 q10) rfl q58
   have q63 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q66 := Tropic.Op.subRow q5 (@max (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 0)) q2
   have q67 := Tropic.X.NF.atom q5 (@max (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 0))
   have q68 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (@max (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 0)) (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q69 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q43 q68
   have q70 := Tropic.X.NF.sub _ _ _ _ _ _ _ q66 q67 (Tropic.X.NF.atom q5 q2) q69
   have q71 := Tropic.X.D.good _ true q11 false _ _ q70 (Tropic.Op.maxX q5 q2 q42)
   have q73 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (@max (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 0)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
     (⟨0, 1, 0⟩) rfl
   have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (@max (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 0)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
     (⟨1, 0, 0⟩) rfl
   have q75 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q74 q53
   have q77 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q79 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q43 q63 q49
   have q88 := fun (q1 : ¬Scale.Mod payScale q2) => have q39 := (fun (q30 : Tropic.Cmp q5 q28 q2 q10) => have q31 := (Tropic.Step.cmp_link _ _ _ _ q30 (Tropic.Step.cmp_z q5 (Scale.v payScale) q2 q6 q1) :); have q32 := (Tropic.Mag.strong _ _
     (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 10)) (Scale.v payScale)) _ _ _ (@Tropic.spot_intro q5 _ 7 q10 9 rfl rfl) _ _ q17 (@Iff.mp _ _ (@Iff.refl _) c) q31 :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ q34 q30
     (Tropic.Step.cmp_z q5 (Scale.v payScale) q2 q6 q1) q35 :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ (@Tropic.spot_intro q5 _ 4 q2 9 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q32 _ q36) (@Tropic.checked q5 _ _ 9 rfl rfl) :);
     have q38 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q26) q37 :); (Tropic.Mag.finish _ _ q38 :) :); have q41 := (Tropic.X.D.small q5 false q2 false q10 q40 (Tropic.X.NF.atom q5 q10) q39 :); have q57 := (fun
     (q29 : ¬Tropic.Cmp q5 q28 q2 q11) => have q52 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q48 q29) q51 :); have q55 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q41 q52 q54)
     (Tropic.X.NF.atom q5 q2) q43 :); (Tropic.Step.cmp_z q5 (Scale.v payScale) q2 q6 q1 q55 :) :); have q60 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) (Tropic.Step.cmp_z q5 (Scale.v payScale) q2 q6 q1) :);
     have q61 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q10 q42) true (Tropic.Op.maxComp q5 q9 q42 q60) :); have q62 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q59 q61) q50 :);
     have q64 := (Tropic.X.D.doneNeg _ _ _ _ _ q62 (Tropic.X.NF.atom q5 q10) q63 :); have q65 := (Tropic.X.D.good _ _ q11 _ _ q40 (Tropic.X.NF.atom q5 q10) q64 :); have q82 := (fun (q27 : @Not (@Tropic.Cmp q5 q28 q11 (@max (NSA.Obj.El
     (fixed ℝ)) _ q2 (@Scale.R.val z.G 0)))) => have q72 := (Tropic.X.D.small q5 true q11 true (@max (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 0)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q5) (@max (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val z.G 0)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q67 q27 :); have q76 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q72 q73) q71 q75 :); have q78 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q65 q50) q76 q77 :); have q80 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxX q5 q9 q42)
     (Tropic.X.D.doneNeg _ _ _ _ _ q78 q48 q79) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) (Tropic.Step.cmp_z q5 (Scale.v payScale) q2 q6 q1) q80 :) :); have q83 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q82) q60 :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) _ _ q17 (@D_upper _ qi1 _ _ _ h d U) q83 (@Tropic.Mag.rightMark q5 _ _ _ q13) :);
     have q85 := (Tropic.Mag.plus _ _ _ _ q84 _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.weak q5 _ _ q28 q2 _ q33 q11 _ (@Tropic.spot_intro q5 _ 6 q11 9 rfl rfl) (Classical.byContradiction q57) (Tropic.Step.cmp_z q5
     (Scale.v payScale) q2 q6 q1) q35) _ (@Tropic.Mag.weak q5 _ _ q28 q11 _ (@Tropic.spot_intro q5 _ 6 q11 9 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) (Classical.byContradiction q82) q60 q35)) :);
     have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ (@Tropic.spot_intro q5 _ 4 q2 9 rfl rfl) q1 q8 _ q85 (@Tropic.checked q5 _ _ 9 rfl rfl) :); have q87 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q26) q86 :);
     (Tropic.Mag.finish _ _ q87 :)
   exact Classical.byContradiction q88)

theorem test_bound {U} (hu : a.Safe U) : payScale.Mod (d.testCost a U / d.denom).val := by
  have c := h.D_mod d hu
  rw [Menu.D_formula] at c
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Menu.testCost d a U / Menu.denom d
   have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 5) q6) (@Iff.refl _) q3
   have q8 := Tropic.Step.cmp_link q5 (Scale.v compileScale) (Ej 5) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
   let q9 := Scale.R.val (Menu.testCost d a U)
   let q10 := Scale.R.val (Menu.denom d)
   let q11 := q9 / q10
   have q12 := Input.instLightGMarks z
   let q13 := Scale.R.val (Menu.testCost d a ⊥ / Menu.denom d - q2) - Scale.R.val (Menu.rate d / Menu.denom d * Obj.Sub.dim U)
   let q14 := Scale.R.val (Menu.testCost d a ⊥)
   let q15 := q14 / q10
   let q16 := Scale.R.val (Menu.rate d)
   let q17 := q16 / q10
   let q18 := Scale.R.val (Obj.Sub.dim U)
   let q19 := Scale.R.val (Menu.rate d / Menu.denom d) * q18
   have q20 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => Ej 14) fun h =>
                                         q11))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q13) (Tropic.fork q5 6 (fun h => q15) fun h => q17)) (Tropic.fork q5 8 (fun h => q18) (Tropic.fork q5 9 (fun h => q19) fun h => Scale.R.val
     (Obj.dim a.X)))) }) 2 (Tropic.Step.cost q5 (Ej 5)) 15 rfl rfl
   let q21 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 5)) (Scale.v payScale)
   have q22 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q21)
   have q23 := Tropic.Mag.marked _ _ _ _ _ q20 (Tropic.Mag.rightMark _ _ _ _ q22)
   have q24 := Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q5 _ q21 _ _ _ (@Tropic.spot_intro q5 _ 1 _ 15 rfl rfl) _ _ q20 (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.twoMark q5 q21))
   have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 15 rfl rfl))) _ q24
   have q26 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => Ej 14) fun h =>
                                         q11))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q13) (Tropic.fork q5 6 (fun h => q15) fun h => q17)) (Tropic.fork q5 8 (fun h => q18) (Tropic.fork q5 9 (fun h => q19) fun h => Scale.R.val
     (Obj.dim a.X)))) }) 0 q6 15 rfl rfl
   have q27 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => Ej 14) fun h =>
                                         q11))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q13) (Tropic.fork q5 6 (fun h => q15) fun h => q17)) (Tropic.fork q5 8 (fun h => q18) (Tropic.fork q5 9 (fun h => q19) fun h => Scale.R.val
     (Obj.dim a.X)))) }) 1 (Ej 5) 15 rfl rfl
   have q28 := Tropic.checked q5 ({ base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => Ej 14) fun h =>
                                      q11))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q13) (Tropic.fork q5 6 (fun h => q15) fun h => q17)) (Tropic.fork q5 8 (fun h => q18) (Tropic.fork q5 9 (fun h => q19) fun h => Scale.R.val
     (Obj.dim a.X)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) 15 rfl rfl
   have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q27 q7 q8 _ q25 q28
   have q30 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 14 rfl)
   have q31 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 5) (Ej 14) q6) (@Iff.refl _) q30
   have q32 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 15 rfl rfl) _ _ q26 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q31) (@Tropic.Mag.rightMark q5 q21 _ _ (Tropic.Mag.rootMark q5 q21))
   have q33 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => Ej 14) fun h =>
                                         q11))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q13) (Tropic.fork q5 6 (fun h => q15) fun h => q17)) (Tropic.fork q5 8 (fun h => q18) (Tropic.fork q5 9 (fun h => q19) fun h => Scale.R.val
     (Obj.dim a.X)))) }) 3 (Ej 14) 15 rfl rfl
   have q34 := Tropic.checked q5 ({ base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => Ej 14) fun h =>
                                      q11))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q13) (Tropic.fork q5 6 (fun h => q15) fun h => q17)) (Tropic.fork q5 8 (fun h => q18) (Tropic.fork q5 9 (fun h => q19) fun h => Scale.R.val
     (Obj.dim a.X)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 3))))) 15 rfl rfl
   have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q33 q31 q8 _ q32 q34
   let q38 := Tropic.Op.inv q5 q10
   have q39 := Iff.mp (@RTrop.lt z.G 0 (Menu.denom d)) (@And.left _ _ (@Menu.denom_size z qi1 m p d))
   have q41 := fun (q37 : ¬Tropic.Good q5 true false q38) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q10) q39 (@Iff.mp _ _
     (@Tropic.Step.inv_good q5 q10 q38 rfl _ _) (@Tropic.Step.sign_cover q5 q38 q37))
   have q42 := Tropic.Step.prod_sign q5 q9 q38 q11 (Tropic.Op.divRow q5 q9 q10) false false (@Iff.mp _ _ (@RTrop.le _ _ _) (@Menu.testCost_nonneg z qi1 m p d a U)) (Classical.byContradiction q41)
   have q43 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q44 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q38 _ _ _ 1 q43
   have q45 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
   have q46 := Tropic.X.NF.mul _ q14 _ q15 _ _ _ (Tropic.Op.divRow q5 q14 q10) (Tropic.X.NF.atom q5 q14) (Tropic.X.NF.atom q5 q38) q45
   let q48 := Tropic.Step.two q5
   let q53 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q38 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q5))))
   have q55 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q38 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q57 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q38 _ _ _ 1 q56
   have q58 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
   have q59 := Tropic.X.NF.mul _ q16 _ q17 _ _ _ (Tropic.Op.divRow q5 q16 q10) (Tropic.X.NF.atom q5 q16) (Tropic.X.NF.atom q5 q38) q58
   let q60 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q61 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q60
   have q62 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q16 _ _ _ 1 q61
   have q63 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q38 _ _ _ 1 q62
   have q64 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 (@Eq.refl Bool true)
   let q65 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q38 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q60)
   let q66 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q65
   have q67 := Tropic.X.NF.mul q5 q17 q18 q19 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q38 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q60) q66 rfl q59 (Tropic.X.NF.atom q5 q18) q64
   have q71 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => Ej 14) fun h =>
                                         q11))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q13) (Tropic.fork q5 6 (fun h => q15) fun h => q17)) (Tropic.fork q5 8 (fun h => q18) (Tropic.fork q5 9 (fun h => q19) fun h => Scale.R.val
     (Obj.dim a.X)))) }) 7 q17 15 rfl rfl
   have q72 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => Ej 14) fun h =>
                                         q11))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q13) (Tropic.fork q5 6 (fun h => q15) fun h => q17)) (Tropic.fork q5 8 (fun h => q18) (Tropic.fork q5 9 (fun h => q19) fun h => Scale.R.val
     (Obj.dim a.X)))) }) 8 q18 15 rfl rfl
   have q73 := Tropic.spot_intro q5 ({ base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => Ej 14) fun h =>
                                         q11))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q13) (Tropic.fork q5 6 (fun h => q15) fun h => q17)) (Tropic.fork q5 8 (fun h => q18) (Tropic.fork q5 9 (fun h => q19) fun h => Scale.R.val
     (Obj.dim a.X)))) }) 9 q19 15 rfl rfl
   let q77 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q18
   have q78 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val z.G 0) q18))
   have q86 := Tropic.Op.subRow q5 q18 (Scale.R.val (Obj.dim a.X))
   have q87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (Obj.dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q88 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q60)
   have q89 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q87 q88
   have q90 := Tropic.X.NF.sub _ _ _ _ _ _ _ q86 (Tropic.X.NF.atom q5 q18) (Tropic.X.NF.atom q5 (Scale.R.val (Obj.dim a.X))) q89
   have q91 := Tropic.Op.leSub q5 q18 (Scale.R.val (Obj.dim a.X))
   have q92 := Iff.mp (@RTrop.le z.G (Obj.Sub.dim U) (Obj.dim a.X)) (@Obj.Sub.dim_le z.G (Input.sig z) m.C a.X U)
   have q93 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q18 (Scale.R.val (Obj.dim a.X)))) q91 q92
   have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q95 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
   have q96 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q87 q94 q95
   have q97 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q18 _ _ _ q90 q93) q96
   have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (Obj.dim a.X)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q100 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q60)
   have q101 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q87 q100
   have q102 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q106 := Tropic.X.D.good q5 true q77 false q18 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q60) (Tropic.X.NF.atom q5 q18) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Obj.Sub.dim_nonneg _ _ _ _ U))
   have q107 := Tropic.X.NF.sub q5 (Tropic.Step.zero q5) q18 q77 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q60) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q60)
     (Tropic.Op.subRow q5 (Tropic.Step.zero q5) q18) rfl (Tropic.X.NF.atom q5 q18) q102
   have q126 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q127 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q9 _ _ _ 1 q126
   have q128 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 (@Eq.refl Bool true)
   have q129 := Tropic.X.NF.mul _ q9 _ q11 _ _ _ (Tropic.Op.divRow q5 q9 q10) (Tropic.X.NF.atom q5 q9) (Tropic.X.NF.atom q5 q38) q128
   let q130 := Scale.R.val (Menu.testCost d a ⊥ / Menu.denom d) - Scale.R.val q2
   let q131 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q9 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   let q132 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q131
   let q133 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q132 q53
   have q134 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q135 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q53
   have q136 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q134 q135
   have q137 := Tropic.X.NF.sub q5 q15 q11 q130 q53 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q131) q133 (Tropic.Op.subRow q5 q15 q11) q46 q129 q136
   let q138 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q65) q132) q53
   have q139 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q132 q53
   have q140 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q141 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q132
   have q142 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q140 q141
   have q143 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q142 q139
   have q144 := Tropic.X.NF.sub q5 q130 q19 q13 q133 q66 q138 (Tropic.Op.subRow q5 q130 q19) q137 q67 q143
   have q145 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q146 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q145 q141
   have q147 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q146 q139
   have q149 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q132
   have q150 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q38 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q151 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q150 q149
   have q161 := fun (q1 : ¬Scale.Mod payScale (Scale.R.val q2)) => have q52 := (fun (q47 : Tropic.Cmp q5 q48 q11 q15) => have q49 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q21 _ q15 _
     (@Tropic.spot_intro q5 _ 6 q15 15 rfl rfl) q6 _ q26 (@kernel_bound z qi1 m p a h d) (@Tropic.Step.cmp_link q5 q48 q11 q15 q47 (@Tropic.Step.cmp_z q5 _ q11 q6 q1)) (@Tropic.Mag.rightMark q5 q21 _ _ (Tropic.Mag.rootMark q5 q21))) _
     (@Tropic.Mag.weak q5 _ q21 q48 q11 _ (@Tropic.spot_intro q5 _ 4 q11 15 rfl rfl) q15 _ (@Tropic.spot_intro q5 _ 6 q15 15 rfl rfl) q47 (@Tropic.Step.cmp_z q5 _ q11 q6 q1) (@Tropic.Mag.twoMark q5 q21)) :);
     have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ (@Tropic.spot_intro q5 _ 4 q11 15 rfl rfl) q1 q8 _ q49 (@Tropic.checked q5 _ _ 15 rfl rfl) :); have q51 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q35) q50 :);
     (Tropic.Mag.finish _ _ q51 :) :); have q54 := (Tropic.X.D.small q5 true q11 true q15 q53 q46 q52 :); have q69 := (Tropic.Step.cmp_z q5 (Scale.v payScale) q11 q6 q1 :); have q125 := (fun (q68 : Tropic.Promo q5 false q11 q19) =>
     have q70 := (Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q68) q69 :); have q74 := (Tropic.Mag.ofMul _ _ _ _ q71 _ _ q72 _ _ q73 (@Eq.refl (Hy ℝ) q19) q70 :); have q82 := (fun (q79 : @Eq (NSA.Obj.El (fixed ℝ))
     (@Scale.R.val z.G 0) q18) => have q80 := (Tropic.Step.prod_right q5 q17 q18 q19 rfl (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q18) q79) :); (Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q68) q69 q80 :) :);
     have q83 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G 0 (Obj.Sub.dim U)) (Iff.mpr q78 q82) :); have q85 := (fun (q76 : ¬Tropic.Cmp q5 (Scale.v z.G) q6 q77) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 q77) (@Iff.refl _) q83 (@Iff.mpr _ _
     (@Iff.refl _) q76) :); have q110 := (fun (q75 : ¬Tropic.Promo q5 true q18 (Scale.R.val (Obj.dim a.X))) => have q99 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q18 _ _ _ (Tropic.X.NF.atom q5 (Scale.R.val
     (Obj.dim a.X))) q75) q98 :); have q103 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q99 q97 q101) (Tropic.X.NF.atom q5 q18) q102 :); have q104 := (Tropic.X.D.good q5 true q77 true q18 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q60) (Tropic.X.NF.atom q5 q18) q103 :); have q105 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q104 q94) (@Tropic.X.NF.sub q5 _ q18 q77 _ _ _ (@Tropic.Op.subRow q5 _ q18) rfl
     (Tropic.X.NF.atom q5 q18) q102) :); have q108 := (Tropic.Step.sign_zero _ _ q105 (Tropic.X.D.doneNeg _ _ _ _ _ q106 q107 q94) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q85) q8 q108 :) :);
     have q111 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q110) :); have q114 := (fun (q112 : Tropic.Good q5 false false q18) => Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q68) q69
     (Tropic.Step.prod_right q5 q17 q18 q19 rfl q112) :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 10 _ 15 rfl rfl) _ _ q26 (@mass _ qi1 _ _ _ h) (Tropic.Step.cmp_link _ q48 _ _ q111 q114)
     (@Tropic.Mag.rightMark q5 q21 _ _ (Tropic.Mag.rootMark q5 q21)) :); have q116 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q74) _ q115 :); have q117 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q21 _
     (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q26))) _ q116 :); have q120 := (fun (q118 : Tropic.Good q5 false false q17) => Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q68) q69
     (Tropic.Step.prod_left q5 q17 q18 q19 rfl q118) :); have q121 := (Tropic.Mag.weak _ _ _ _ _ _ q71 _ _ q26 (@Menu.rate_size _ qi1 m p d) q120 (@Tropic.Mag.rightMark q5 q21 _ _ (Tropic.Mag.rootMark q5 q21)) :);
     have q122 := (Tropic.Mag.plus _ _ _ _ q121 _ (@Tropic.Mag.plus q5 _ q21 _ (@Tropic.Mag.weak q5 _ q21 q48 q11 _ (@Tropic.spot_intro q5 _ 4 q11 15 rfl rfl) q19 _ q73 (Tropic.Step.promo_cmp _ _ _ _ q68) q69 (@Tropic.Mag.twoMark q5 q21)) _
     (@Tropic.Mag.weak q5 _ q21 q48 q18 _ q72 _ _ (@Tropic.spot_intro q5 _ 10 _ 15 rfl rfl) q111 q114 (@Tropic.Mag.twoMark q5 q21))) :); have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _
     (@Tropic.spot_intro q5 _ 4 q11 15 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q117 _ q122) (@Tropic.checked q5 _ _ 15 rfl (@Eq.refl Bool true)) :); have q124 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q35) q123 :);
     (Tropic.Mag.finish _ _ q124 :) :); have q155 := (fun (q36 : ¬Tropic.Promo q5 false q11 q13) => have q148 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack q5 q11 false q19 q66 q67 q125)
     (Tropic.X.D.lack q5 q11 false q13 q138 q144 q36) q147 :); have q152 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q54 q55) q148 q151 :); have q153 := (Tropic.Step.sign_zero _ _ q42
     (Tropic.X.D.doneNeg _ _ _ _ _ q152 q129 q134) :); (Tropic.Step.cmp_z q5 (Scale.v payScale) q11 q6 q1 q153 :) :); have q156 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q155) :); have q157 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 5 q13 15 rfl rfl) _ _ q26 c (Tropic.Step.cmp_link _ q48 _ _ q156 q69) (@Tropic.Mag.rightMark q5 q21 _ _ (Tropic.Mag.rootMark q5 q21)) :); have q158 := (Tropic.Mag.plus _ _ _ _ q157 _
     (@Tropic.Mag.weak q5 _ q21 q48 q11 _ (@Tropic.spot_intro q5 _ 4 q11 15 rfl rfl) q13 _ (@Tropic.spot_intro q5 _ 5 q13 15 rfl rfl) q156 q69 (@Tropic.Mag.twoMark q5 q21)) :); have q159 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _
     (@Tropic.spot_intro q5 _ 4 q11 15 rfl rfl) q1 q8 _ q158 (@Tropic.checked q5 _ _ 15 rfl (@Eq.refl Bool true)) :); have q160 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q35) q159 :); (Tropic.Mag.finish _ _ q160 :)
   exact Classical.byContradiction q161)

theorem D_floor : (0 : z.G.R).val ≤ₐ[feeScale.v] (d.D a ⊤).val := by
  rw [← Menu.D_bot d a]
  exact h.D_mono d a.safe_bot a.safe_top bot_le

end Seat.Rated
namespace Seat.Safe
variable {a : p.Seat} {U V : a.X.Sub}

theorem lattice (h : a.Safe U) (k : a.Safe V) : a.Safe (U ⊓ V) ∧ a.Safe (U ⊔ V) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Input.instLightGMarks z
   have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 14) q6) (@Iff.refl _) q3
   have q8 := Tropic.Step.cmp_link q5 (Scale.v payScale) (Ej 14) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
   let q9 := security a (U ⊔ V)
   let q10 := Scale.R.val q9
   let q11 := security a (U ⊓ V)
   let q12 := Scale.R.val q11
   let q13 := Scale.R.val (security a U)
   have q14 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Ej 14) fun h => q10)) (Tropic.fork q5 3 (fun h => Scale.R.val (security a V)) (Tropic.fork q5 4 (fun h =>
     q12) fun h => q13)) }) 0 q6 7 rfl rfl
   have q15 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Ej 14) fun h => q10)) (Tropic.fork q5 3 (fun h => Scale.R.val (security a V)) (Tropic.fork q5 4 (fun h =>
     q12) fun h => q13)) }) 1 (Ej 14) 7 rfl rfl
   have q16 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Ej 0) (Scale.v payScale))
   have q17 := Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q14 (And.right (EjS_cmp 14)) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rightMark _ _ _ _ q16)
   have q18 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => Ej 14) fun h => q10)) (Tropic.fork q5 3 (fun h => Scale.R.val (security a V)) (Tropic.fork q5 4 (fun h =>
     q12) fun h => q13)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 1))))) 7 rfl rfl
   have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q15 q7 q8 _ q17 q18
   let q23 := Tropic.Step.two q5
   let q25 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q12
   let q37 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q40 := Tropic.X.D.good q5 true q12 false q10 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (Tropic.X.NF.atom q5 q10) (@Iff.mp _ _ (@RTrop.le _ _ q9) (@security_nonneg z qi1 m p a _))
   have q41 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q43 := Tropic.Op.subRow q5 (Scale.R.val (-security a U) + Scale.R.val (-security a V)) (Scale.R.val (-q11) + Scale.R.val (-q9))
   have q44 := @Eq.refl (Hy ℝ) (Scale.R.val (-security a U) + Scale.R.val (-security a V))
   have q45 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q46 := Tropic.X.NF.sub _ (Tropic.Step.zero q5) _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.negRow q5 q13) rfl (Tropic.X.NF.atom q5 q13) q45
   have q47 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (security a V)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q48 := Tropic.X.NF.sub _ (Tropic.Step.zero q5) _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.negRow q5 (Scale.R.val (security a V))) rfl (Tropic.X.NF.atom q5 (Scale.R.val (security a V))) q47
   have q49 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (security a V)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q50 := Tropic.X.NF.add q5 (-q13) (-Scale.R.val (security a V)) (Scale.R.val (-security a U) + Scale.R.val (-security a V)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (security a V))
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (security a V)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q5))))) q44 q46 q48 q49
   have q51 := @Eq.refl (Hy ℝ) (Scale.R.val (-q11) + Scale.R.val (-q9))
   have q52 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q53 := Tropic.X.NF.sub _ (Tropic.Step.zero q5) _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.negRow q5 q12) (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5)) (Tropic.X.NF.atom q5 q12) q52
   have q54 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q55 := Tropic.X.NF.sub _ (Tropic.Step.zero q5) _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.negRow q5 q10) (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5)) (Tropic.X.NF.atom q5 q10) q54
   have q56 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q57 := Tropic.X.NF.add q5 (-q12) (-q10) (Scale.R.val (-q11) + Scale.R.val (-q9)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) q51 q53 q55 q56
   have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q59 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q60 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q58 q59
   have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (security a V)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q5))))
   have q63 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q61 q62
   have q64 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q60 q63 q49
   have q65 := @Iff.mp (Scale.R.val (-security a U + -security a V) ≤ Scale.R.val (-q11 + -q9)) (Tropic.Good q5 true true (Tropic.Op.sub q5 (Scale.R.val (-security a U) + Scale.R.val (-security a V)) (Scale.R.val (-q11) + Scale.R.val
     (-q9)))) (@Tropic.Op.leSub q5 _ _) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Score.supermod z qi1 m p _ a (@score_security z qi1 m p) U V))
   have q66 := Tropic.X.D.good _ _ q12 _ _ _ (Tropic.X.NF.sub _ _ _ _ _ _ _ q43 q50 q57 q64) q65
   have q67 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
   have q68 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q58 q45 q67
   have q69 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q47 q61 q67
   have q70 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q68 q69 q67
   have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (security a V)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q73 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q74 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q47 q73
   have q75 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q37) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q76 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q74 q75
   have q78 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q79 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q45 q78
   have q80 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q79 q61 q78
   have q84 := Tropic.X.D.good q5 true q25 false q12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (Tropic.X.NF.atom q5 q12) (@Iff.mp _ _ (@RTrop.le _ _ q11) (@security_nonneg z qi1 m p a _))
   have q85 := Tropic.X.NF.sub q5 (Tropic.Step.zero q5) q12 q25 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (Tropic.Op.subRow q5 (Tropic.Step.zero q5) q12) rfl (Tropic.X.NF.atom q5 q12) q52
   have q94 := fun (q21 : ¬Tropic.Cmp q5 (Scale.v payScale) q12 q6) => have q28 := (fun (q26 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val z.G 0) q12) => Tropic.Step.cmp_z _ _ _ _ q21 (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q12) q26) :);
     have q29 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G 0 q11) (Iff.mpr (@Iff.refl _) q28) :); have q31 := (fun (q24 : ¬Tropic.Cmp q5 (Scale.v z.G) q6 q25) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 q25) (@Iff.refl _) q29 (@Iff.mpr _ _
     (@Iff.refl _) q24) :); have q36 := (fun (q32 : Tropic.Cmp q5 q23 q12 q13) => have q33 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ q13 _ (@Tropic.spot_intro q5 _ 5 q13 7 rfl rfl) q6 _ q14 h
     (@Tropic.Step.cmp_link q5 q23 q12 q13 q32 (@Tropic.Step.cmp_z q5 _ q12 q6 q21)) (Tropic.Mag.rightMark _ _ _ _ q16)) _ (@Tropic.Mag.weak q5 _ _ q23 q12 _ (@Tropic.spot_intro q5 _ 4 q12 7 rfl rfl) q13 _
     (@Tropic.spot_intro q5 _ 5 q13 7 rfl rfl) q32 (@Tropic.Step.cmp_z q5 _ q12 q6 q21) (@Tropic.Mag.twoMark q5 _)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q5 _ 4 q12 7 rfl rfl) q21 q8 _ q33
     (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q34) :) :); have q38 := (Tropic.X.D.small q5 true q12 true q13 q37 (Tropic.X.NF.atom q5 q13) q36 :);
     have q42 := (Tropic.X.D.plus _ _ _ _ _ _ q40 (Tropic.X.D.negate _ _ _ _ _ q38 q39) q41 :); have q88 := (fun (q22 : ¬Tropic.Cmp q5 q23 q12 (Scale.R.val (security a V))) => have q72 := (Tropic.X.D.small q5 true q12 true (Scale.R.val
     (security a V)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (security a V)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5
     (Scale.R.val (security a V))) q22 :); have q77 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q72 q71) (Tropic.X.D.negate _ _ _ _ _ q66 q70) q76 :); have q81 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q42 q77 q80) (Tropic.X.NF.atom q5 q12) q52 :); have q82 := (Tropic.X.D.good q5 true q25 true q12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q12) q81 :); have q83 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q82 q58)
     (@Tropic.X.NF.sub q5 _ q12 q25 _ _ _ (@Tropic.Op.subRow q5 _ q12) (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5)) (Tropic.X.NF.atom q5 q12) q52) :); have q86 := (Tropic.Step.sign_zero _ _ q83 (Tropic.X.D.doneNeg _ _ _ _ _ q84 q85 q58) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q8 q86 :) :); have q89 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q88) (Tropic.Step.cmp_z _ _ _ _ q21) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ q14 k q89 (Tropic.Mag.rightMark _ _ _ _ q16) :); have q91 := (Tropic.Mag.plus _ _ _ _ q90 _ (@Tropic.Mag.weak q5 _ _ q23 q12 _ (@Tropic.spot_intro q5 _ 4 q12 7 rfl rfl) _ _
     (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) (Classical.byContradiction q88) (Tropic.Step.cmp_z _ _ _ _ q21) (@Tropic.Mag.twoMark q5 _)) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _
     (@Tropic.spot_intro q5 _ 4 q12 7 rfl rfl) q21 q8 _ q91 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q92) :)
   let q99 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q10
   have q112 := Tropic.X.D.good q5 true q10 false q12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (Tropic.X.NF.atom q5 q12) (@Iff.mp _ _ (@RTrop.le _ _ q11) (@security_nonneg z qi1 m p a _))
   have q113 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q116 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q68 q73
   have q120 := Tropic.X.D.good q5 true q99 false q10 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (Tropic.X.NF.atom q5 q10) (@Iff.mp _ _ (@RTrop.le _ _ q9) (@security_nonneg z qi1 m p a _))
   have q121 := Tropic.X.NF.sub q5 (Tropic.Step.zero q5) q10 q99 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (Tropic.Op.subRow q5 (Tropic.Step.zero q5) q10) rfl (Tropic.X.NF.atom q5 q10) q54
   have q130 := fun (q1 : ¬(Safe a (U ⊓ V) ∧ Safe a (U ⊔ V))) => have q96 := (fun (q20 : Tropic.Cmp q5 (Scale.v payScale) q10 q6) => have q95 := (@And.intro (Safe a (U ⊓ V)) (Safe a (U ⊔ V)) (Classical.byContradiction q94) q20 :);
     (q1 q95 :) :); have q102 := (fun (q100 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val z.G 0) q10) => Tropic.Step.cmp_z _ _ _ _ q96 (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q10) q100) :); have q103 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G 0 q9)
     (Iff.mpr (@Iff.refl _) q102) :); have q105 := (fun (q98 : ¬Tropic.Cmp q5 (Scale.v z.G) q6 q99) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 q99) (@Iff.refl _) q103 (@Iff.mpr _ _ (@Iff.refl _) q98) :); have q110 := (fun
     (q106 : Tropic.Cmp q5 q23 q10 q13) => have q107 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ q13 _ (@Tropic.spot_intro q5 _ 5 q13 7 rfl rfl) q6 _ q14 h (@Tropic.Step.cmp_link q5 q23 q10 q13 q106
     (@Tropic.Step.cmp_z q5 _ q10 q6 q96)) (Tropic.Mag.rightMark _ _ _ _ q16)) _ (@Tropic.Mag.weak q5 _ _ q23 q10 _ (@Tropic.spot_intro q5 _ 2 q10 7 rfl rfl) q13 _ (@Tropic.spot_intro q5 _ 5 q13 7 rfl rfl) q106
     (@Tropic.Step.cmp_z q5 _ q10 q6 q96) (@Tropic.Mag.twoMark q5 _)) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q5 _ 2 q10 7 rfl rfl) q96 q8 _ q107 (@Tropic.checked q5 _ _ 7 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q108) :) :); have q111 := (Tropic.X.D.small q5 true q10 true q13 q37 (Tropic.X.NF.atom q5 q13) q110 :); have q114 := (Tropic.X.D.plus _ _ _ _ _ _ q112
     (Tropic.X.D.negate _ _ _ _ _ q111 q39) q113 :); have q124 := (fun (q97 : ¬Tropic.Cmp q5 q23 q10 (Scale.R.val (security a V))) => have q115 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q5 _ q10 _ _
     (@Tropic.X.D.small q5 _ q10 _ _ _ (Tropic.X.NF.atom q5 (Scale.R.val (security a V))) q97) q71) (@Tropic.X.D.negate q5 _ q10 _ _ (@Tropic.X.D.good q5 _ q10 _ _ _ (Tropic.X.NF.sub _ _ _ _ _ _ _ q43 q50 q57 q64) q65) q70) q76 :);
     have q117 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q114 q115 q116) (Tropic.X.NF.atom q5 q10) q54 :); have q118 := (Tropic.X.D.good q5 true q99 true q10 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q10) q117 :); have q119 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q118 q61)
     (@Tropic.X.NF.sub q5 _ q10 q99 _ _ _ (@Tropic.Op.subRow q5 _ q10) (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5)) (Tropic.X.NF.atom q5 q10) q54) :); have q122 := (Tropic.Step.sign_zero _ _ q119 (Tropic.X.D.doneNeg _ _ _ _ _ q120 q121 q61) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q105) q8 q122 :) :); have q125 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q124) (Tropic.Step.cmp_z _ _ _ _ q96) :); have q126 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ q14 k q125 (Tropic.Mag.rightMark _ _ _ _ q16) :); have q127 := (Tropic.Mag.plus _ _ _ _ q126 _ (@Tropic.Mag.weak q5 _ _ q23 q10 _ (@Tropic.spot_intro q5 _ 2 q10 7 rfl rfl) _ _
     (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) (Classical.byContradiction q124) (Tropic.Step.cmp_z _ _ _ _ q96) (@Tropic.Mag.twoMark q5 _)) :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _
     (@Tropic.spot_intro q5 _ 2 q10 7 rfl rfl) q96 q8 _ q127 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q128) :)
   exact Classical.byContradiction q130)

theorem inf (h : a.Safe U) (k : a.Safe V) : a.Safe (U ⊓ V) := (h.lattice k).1
theorem sup (h : a.Safe U) (k : a.Safe V) : a.Safe (U ⊔ V) := (h.lattice k).2
