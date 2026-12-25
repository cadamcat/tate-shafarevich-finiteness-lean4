-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Move
public import OAI.NumberTheory.EllipticRank.XTR.Play.Band

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {H : Scale} [Deep H] {μ : HX.Sig H} {B : HX H μ} {D : Lab B}
open Gain

namespace Deck.Expense
variable {L : ℝˢ} {d : Deck E} {e : Deck D}

theorem power (k : d.Expense e L) (g : Gain) (t) :
    (g.on (e.tok t)).energy.val ≤ₐ[polish.v] L * (g.on (d.tok t)).energy.val :=
  k.energy t (g:=g.curve H) rfl g.tame
private theorem both_d (d : Deck E) (g : Gain) (t u) :
    ((g.on (d.tok t)).d2 (g.on (d.tok u))).val =ₐ[polish.v]
      g.val^2 * ((d.tok t).d2 (d.tok u)).val := by
  rw [Gain.d2]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Ray.d2 (d.tok t) (d.tok u)
   let q3 := Scale.R.val (cash g G ^ 2 * q2)
   let q4 := g.val ^ 2
   let q5 := Scale.R.val q2
   let q6 := q4 * q5
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Q 509000000
   have q12 := fun (q7 : Tropic.Good q9 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q9 true true q10) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q10 true q7)
   let q13 := Tropic.Step.one q9
   have q14 := Tropic.Step.cmp_link q9 (Scale.v polish) q10 q13 (@And.right _ _ (@QS_cmp _)) q12
   let q15 := Tropic.Step.cost q9 (Scale.v polish)
   let q16 := Scale.R.val (Scale.res G g.val)
   let q17 := g.val - q16
   let q18 := q3 - q6
   let q19 := Tropic.Op.mul q9 q17 q17
   let q20 := Scale.R.val (cash g G) ^ 2
   let q21 := Tropic.Op.sub q9 q20 q4
   let q22 := Tropic.Op.mul q9 q5 q21
   let q23 := Scale.R.val (cash g G ^ 2) * q5
   let q24 := Tropic.Op.mul q9 q16 q17
   have q25 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q13) (Tropic.fork q9 2 (fun h => Scale.v polish) fun h => q10)) (Tropic.fork q9 5
                                         (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => Q 510000000) (Tropic.fork q9 6 (fun h => q17) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5)
     fun h => q19) (Tropic.fork q9 10 (fun h => q21) fun h => q22)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => g.val) fun h => q16) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => q23) fun h => q24)))) }) 4
     (Tropic.Step.cost q9 q10) 29 rfl rfl
   let q26 := Tropic.Step.two q9
   let q27 := Tropic.Mag.join q9 (Tropic.Mag.join q9 q26 q10) (Scale.v G)
   have q28 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q27)
   have q29 := Tropic.Mag.marked _ _ _ _ _ q25 (Tropic.Mag.rightMark _ _ _ _ q28)
   have q30 := Tropic.Mag.plus _ _ _ _ q29 _ (@Tropic.Mag.weak q9 _ q27 q26 q10 _ (@Tropic.spot_intro q9 _ 3 q10 29 rfl rfl) _ _ q25 (@Tropic.Step.cost_lb q9 q10) q12 (@Tropic.Mag.leftMark q9 q27 q26 q10 q28))
   have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 1 q13 29 rfl rfl))) _ q30
   have q32 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q13) (Tropic.fork q9 2 (fun h => Scale.v polish) fun h => q10)) (Tropic.fork q9 5
                                         (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => Q 510000000) (Tropic.fork q9 6 (fun h => q17) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5)
     fun h => q19) (Tropic.fork q9 10 (fun h => q21) fun h => q22)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => g.val) fun h => q16) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => q23) fun h =>
     q24)))) }) 1 q13 29 rfl rfl
   have q33 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q13) (Tropic.fork q9 2 (fun h => Scale.v polish) fun h => q10)) (Tropic.fork q9 5
                                         (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => Q 510000000) (Tropic.fork q9 6 (fun h => q17) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5)
     fun h => q19) (Tropic.fork q9 10 (fun h => q21) fun h => q22)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => g.val) fun h => q16) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => q23) fun h =>
     q24)))) }) 3 q10 29 rfl rfl
   have q34 := @Iff.mp _ (¬Tropic.Cmp q9 q26 q10 q13) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q35 := Tropic.checked q9 ({ base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q13) (Tropic.fork q9 2 (fun h => Scale.v polish) fun h => q10)) (Tropic.fork q9 5
                                      (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => Q 510000000) (Tropic.fork q9 6 (fun h => q17) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5) fun h =>
     q19) (Tropic.fork q9 10 (fun h => q21) fun h => q22)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => g.val) fun h => q16) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => q23) fun h => q24)))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
   have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q33 q34 q14 _ q31 q35
   have q37 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
   have q38 := @Iff.mp _ (¬Tropic.Cmp q9 q10 (Q 510000000) q13) (@Iff.refl _) (Q_gap q37)
   have q39 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 5 _ 29 rfl rfl) _ _ q32 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q38) (@Tropic.Mag.rightMark q9 q27 _ _ (Tropic.Mag.rootMark q9 q27))
   have q40 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q13) (Tropic.fork q9 2 (fun h => Scale.v polish) fun h => q10)) (Tropic.fork q9 5
                                         (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => Q 510000000) (Tropic.fork q9 6 (fun h => q17) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5)
     fun h => q19) (Tropic.fork q9 10 (fun h => q21) fun h => q22)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => g.val) fun h => q16) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => q23) fun h => q24)))) }) 5
     (Q 510000000) 29 rfl rfl
   have q41 := Tropic.checked q9 ({ base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q13) (Tropic.fork q9 2 (fun h => Scale.v polish) fun h => q10)) (Tropic.fork q9 5
                                      (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => Q 510000000) (Tropic.fork q9 6 (fun h => q17) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5) fun h =>
     q19) (Tropic.fork q9 10 (fun h => q21) fun h => q22)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => g.val) fun h => q16) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => q23) fun h => q24)))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) 29 rfl rfl
   have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q40 q38 q14 _ q39 q41
   have q47 := fun (q45 : Tropic.Good q9 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q45)
   have q53 := fun (q44 : Tropic.Cmp q9 q26 q15 q13) => have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 0 q15 29 rfl rfl) _ _ q32 q44 q47 (Tropic.Mag.rootMark q9 q26) :); have q49 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q9 _ q26 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q32))) _ q48 :); have q50 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q9 _ 0 q15 29 rfl rfl) _ q49 (@Tropic.checked q9 _ _ 29 rfl rfl) :);
     have q51 := (Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ q32 (@And.right _ _ (@QS_cmp _)) q12 q50 :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q33 q34 q14 _ q51 (@Tropic.checked q9 _ _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :)
   have q54 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q13) (Tropic.fork q9 2 (fun h => Scale.v polish) fun h => q10)) (Tropic.fork q9 5
                                         (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => Q 510000000) (Tropic.fork q9 6 (fun h => q17) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5)
     fun h => q19) (Tropic.fork q9 10 (fun h => q21) fun h => q22)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => g.val) fun h => q16) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => q23) fun h =>
     q24)))) }) 0 q15 29 rfl rfl
   have q55 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q13) (Tropic.fork q9 2 (fun h => Scale.v polish) fun h => q10)) (Tropic.fork q9 5
                                         (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => Q 510000000) (Tropic.fork q9 6 (fun h => q17) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5)
     fun h => q19) (Tropic.fork q9 10 (fun h => q21) fun h => q22)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => g.val) fun h => q16) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => q23) fun h => q24)))) }) 2
     (Scale.v polish) 29 rfl rfl
   have q56 := Tropic.Mag.weak _ _ _ q26 _ _ q54 _ _ q55 (Tropic.Step.cost_ub _ _ q53) q47 (Tropic.Mag.leftMark _ _ _ _ q28)
   have q57 := Tropic.Mag.plus _ _ _ _ q56 _ (@Tropic.Mag.weak q9 _ q27 q10 _ _ q55 q13 _ q32 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q9 q26 q15 _ (Tropic.Step.cost_ub _ _ q53) q47) (Tropic.Mag.rightMark _ _ _ _ q28))
   have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q27 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q32))) _ q57
   have q59 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q9 _ 0 q15 29 rfl rfl) _ q58 (@Tropic.checked q9 _ _ 29 rfl rfl)
   have q63 := fun (q43 : ¬Tropic.Cmp q9 (Scale.v G) g.val q13) => have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 12 _ 29 rfl rfl) _ _ q32 (And.right (cost g)) (Tropic.Step.cmp_z _ _ _ _ q43) q59 :);
     have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ (@Tropic.spot_intro q9 _ 12 _ 29 rfl rfl) q43 q14 _ q60 (@Tropic.checked q9 _ _ 29 rfl rfl) :); have q62 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q42) q61 :);
     (Tropic.Mag.finish _ _ q62 :)
   have q64 := Tropic.Op.impApp _ _ (@Scale.res_approx G g.val) (Classical.byContradiction q63)
   have q65 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q13 q17) (@Iff.refl _) q64
   let q68 := Tropic.Op.mul q9 q17 (Tropic.Op.add q9 q16 g.val)
   have q72 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q73 := @Cash.Proof.preB _ (Tropic.X.NF.setup q9) q16 _ _ _ 1 1 q72
   have q74 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
   have q75 := Tropic.X.NF.mul _ q16 q16 q20 _ _ _ (Tropic.Op.powTwo q9 q16) (Tropic.X.NF.atom q9 q16) (Tropic.X.NF.atom q9 q16) q74
   have q76 := @Cash.Proof.preB _ (Tropic.X.NF.setup q9) g.val _ _ _ 1 1 q72
   have q77 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
   have q78 := Tropic.X.NF.mul _ g.val g.val q4 _ _ _ (Tropic.Op.powTwo q9 g.val) (Tropic.X.NF.atom q9 g.val) (Tropic.X.NF.atom q9 g.val) q77
   have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) g.val (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q80 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q81 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q80
   have q82 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q79 q81
   have q83 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q20 q4) q75 q78 q82
   let q84 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q85 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q9) q84
   have q86 := @Cash.Proof.preR _ (Tropic.X.NF.setup q9) q16 _ _ _ 2 q85
   have q87 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 (@Eq.refl Bool true)
   have q88 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) g.val (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q89 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q5 _ _ _ 1 q88
   have q90 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q89 rfl
   let q91 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 2) q84)
   let q92 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q5 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) g.val (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q93 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q91 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q92)
   have q94 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q87 q90 q93
   have q95 := Tropic.X.NF.mul _ q5 _ q22 _ _ _ rfl (Tropic.X.NF.atom q9 q5) q83 q94
   let q96 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q84
   have q97 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q84
   have q98 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q16 _ _ _ 2 q97
   have q99 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
   have q100 := Tropic.X.NF.mul q9 q20 q5 q23 q80 q96 q91 (@Eq.refl (Hy ℝ) q23) q75 (Tropic.X.NF.atom q9 q5) q99
   have q101 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) g.val (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q102 := @Cash.Proof.preR _ (Tropic.X.NF.setup q9) q5 _ _ _ 1 q101
   have q103 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
   let q104 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) g.val (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   let q105 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q92
   have q106 := Tropic.X.NF.mul q9 q4 q5 q6 q104 q96 q105 rfl q78 (Tropic.X.NF.atom q9 q5) q103
   have q107 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q108 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q91
   have q109 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q107 q108
   have q110 := Tropic.X.NF.sub q9 q23 q6 q18 q91 q105 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q92) q91) (Tropic.Op.subRow q9 q23 q6) q100 q106 q109
   have q115 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q73 rfl
   have q116 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) g.val (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q117 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q16 _ _ _ 1 q116
   have q118 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q117 rfl
   let q119 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) g.val (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q120 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q119)
   have q121 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q115 q118 q120
   have q122 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) g.val (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q123 := @Cash.Proof.preR _ (Tropic.X.NF.setup q9) q16 _ _ _ 1 q122
   have q124 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
   have q125 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q119) q104
   have q126 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q124 q77 q125
   have q127 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q119 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q128 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) q104
   have q129 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 2)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) q104)
   have q130 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q128 q127 q129
   have q131 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q121 q126 q130
   have q132 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q133 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) g.val (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q134 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q133
   have q135 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q132 q134
   have q136 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 g.val q16) (Tropic.X.NF.atom q9 g.val) (Tropic.X.NF.atom q9 q16) q135
   let q137 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q138 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q137 q133
   have q139 := Tropic.X.NF.add q9 q16 g.val (Tropic.Op.add q9 q16 g.val) q137 q133 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q137 q133) (@Eq.refl (Hy ℝ) (Tropic.Op.add q9 q16 g.val)) (Tropic.X.NF.atom q9 q16)
     (Tropic.X.NF.atom q9 g.val) q138
   have q140 := Tropic.X.NF.mul _ q17 _ q68 _ _ _ (@Eq.refl (Hy ℝ) q68) q136 q139 q131
   have q141 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q142 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) g.val (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q143 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
   have q144 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q141 q142 q143
   have q154 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q27 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q32))) 2
   have q159 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q13) (Tropic.fork q9 2 (fun h => Scale.v polish) fun h => q10)) (Tropic.fork q9 5
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => Q 510000000) (Tropic.fork q9 6 (fun h => q17) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5)
     fun h => q19) (Tropic.fork q9 10 (fun h => q21) fun h => q22)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => g.val) fun h => q16) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => q23) fun h => q24)))) }) 8 q5 29 rfl rfl
   have q160 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q9 q27)
   have q171 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q13) (Tropic.fork q9 2 (fun h => Scale.v polish) fun h => q10)) (Tropic.fork q9 5
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => Q 510000000) (Tropic.fork q9 6 (fun h => q17) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5)
     fun h => q19) (Tropic.fork q9 10 (fun h => q21) fun h => q22)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => g.val) fun h => q16) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => q23) fun h =>
     q24)))) }) 13 q16 29 rfl rfl
   have q172 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q13) (Tropic.fork q9 2 (fun h => Scale.v polish) fun h => q10)) (Tropic.fork q9 5
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => Q 510000000) (Tropic.fork q9 6 (fun h => q17) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5)
     fun h => q19) (Tropic.fork q9 10 (fun h => q21) fun h => q22)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => g.val) fun h => q16) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => q23) fun h =>
     q24)))) }) 14 q20 29 rfl rfl
   have q176 := Tropic.X.G.upper q9 (XRTrop.residue G) q23 (XRTrop.val G (cash g G ^ 2 * q2 :)) (@Eq.refl Bool true)
   have q177 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q13) (Tropic.fork q9 2 (fun h => Scale.v polish) fun h => q10)) (Tropic.fork q9 5
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => Q 510000000) (Tropic.fork q9 6 (fun h => q17) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5)
     fun h => q19) (Tropic.fork q9 10 (fun h => q21) fun h => q22)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => g.val) fun h => q16) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => q23) fun h =>
     q24)))) }) 15 q23 29 rfl rfl
   have q193 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q73 rfl
   have q194 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
   have q195 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q119)
   have q196 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q193 q194 q195
   have q197 := Tropic.X.NF.mul _ q16 _ q24 _ _ _ (@Eq.refl (Hy ℝ) q24) (Tropic.X.NF.atom q9 q16) q136 q196
   have q198 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q199 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q198 rfl
   have q200 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q119
   have q201 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q200 rfl
   have q202 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 2, 0⟩) q119)
   have q203 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q199 q201 q202
   have q205 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q73 rfl
   have q206 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q80 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q119)
   have q207 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q205 q118 q206
   have q208 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q123 rfl
   have q209 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q119) q104
   have q210 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q208 q77 q209
   have q211 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q80 q104
   have q212 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q119 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q213 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q80 q104) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 2, 0⟩) q119)
   have q214 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q211 q212 q213
   have q215 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q207 q210 q214
   have q216 := Tropic.X.NF.mul _ _ _ q19 _ _ _ (@Eq.refl (Hy ℝ) q19) q136 q136 q215
   have q217 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q119 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q218 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q219 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q218 q142 q143
   have q220 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q219 q217 q143
   have q222 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q223 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q80 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) g.val (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q224 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q222 q223
   have q225 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q80 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) g.val (nat_lit 2)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))))
   have q226 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q224 q217 q225
   have q230 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q13) (Tropic.fork q9 2 (fun h => Scale.v polish) fun h => q10)) (Tropic.fork q9 5
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => Q 510000000) (Tropic.fork q9 6 (fun h => q17) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5)
     fun h => q19) (Tropic.fork q9 10 (fun h => q21) fun h => q22)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => g.val) fun h => q16) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => q23) fun h =>
     q24)))) }) 10 q21 29 rfl rfl
   have q231 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q13) (Tropic.fork q9 2 (fun h => Scale.v polish) fun h => q10)) (Tropic.fork q9 5
                                          (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => Q 510000000) (Tropic.fork q9 6 (fun h => q17) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5)
     fun h => q19) (Tropic.fork q9 10 (fun h => q21) fun h => q22)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => g.val) fun h => q16) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => q23) fun h =>
     q24)))) }) 9 q19 29 rfl rfl
   have q251 := fun (q1 : ¬AlmostEq (Scale.v polish) q3 q6) => have q71 := (fun (q70 : ¬Tropic.Cmp q9 (Scale.v polish) q13 q18) => q1 (@Iff.mpr _ _ (@Iff.refl _) q70) :); have q113 := (fun (q69 : ¬Tropic.Cmp q9 q26 q18 q22) =>
     have q111 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q95 q69) q110 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q14 q111 :) :); have q114 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q71) q14 :); have q148 := (fun (q67 : ¬Tropic.Cmp q9 q26 q21 q68) => have q145 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q140 q67) q144 :);
     have q146 := (Tropic.Step.prod_right _ q5 _ q22 rfl (Tropic.X.D.donePos _ _ _ _ q145 q83) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q114 q146 :) :); have q151 := (fun (q149 : Tropic.Good q9 false false q21) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q114 (Tropic.Step.prod_right _ q5 _ q22 rfl q149) :); have q153 := (fun (q66 : Tropic.Good q9 false false q17) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q148) q151 (@Tropic.Step.prod_left q9 q17 _ q68 (@Eq.refl (Hy ℝ) q68) q66) :); have q155 := (Tropic.Mag.plus _ _ _ _ q154 _ (@Tropic.Mag.weak q9 _ q27 _ q13 _ q32 q18 _
     (@Tropic.spot_intro q9 _ 7 q18 29 rfl rfl) (Classical.byContradiction q71) q14 q59) :); have q158 := (fun (q156 : Tropic.Good q9 false false q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q114
     (Tropic.Step.prod_left q9 q5 q21 q22 rfl q156) :); have q161 := (Tropic.Mag.weak q9 ({ base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q13) (Tropic.fork q9 2 (fun h =>
                                                                                              Scale.v polish) fun h => q10)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => Q 510000000) (Tropic.fork q9 6
                                                                                              (fun h => q17) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5) fun h => q19) (Tropic.fork q9 10 (fun h =>
     q21) fun h => q22)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => g.val) fun h => q16) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => q23) fun h => q24)))) }) q27 (Scale.v G) q5 (Tropic.Pack.spot
     (Nat.pow 29 8)) q159 q13 (Tropic.Pack.spot (Nat.pow 29 1)) q32 (Tropic.X.G.upper _ _ _ (XRTrop.val G q2) rfl) q158 q160 :); have q162 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q9 _ q27 _ q17 _
     (@Tropic.spot_intro q9 _ 6 q17 29 rfl rfl) q13 _ q32 q65 q153) _ q161 :); have q163 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q27 _ (@Tropic.Mag.ofMul q9 _ q17 _ (@Tropic.spot_intro q9 _ 6 q17 29 rfl rfl) q17 _
     (@Tropic.spot_intro q9 _ 6 q17 29 rfl rfl) q19 _ (@Tropic.spot_intro q9 _ 9 q19 29 rfl rfl) rfl (@Tropic.Step.prod_nz q9 q17 q17 q19 rfl q153 q153))) _ (@Tropic.Mag.ofUnit q9 _ q27 _ (@Tropic.Mag.ofMul q9 _ q5 _ q159 q21 _
     (@Tropic.spot_intro q9 _ 10 q21 29 rfl rfl) q22 _ (@Tropic.spot_intro q9 _ 11 q22 29 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q26 q18 q22 (Classical.byContradiction q113) q114))) :); have q179 := (Tropic.Mag.strong _ _ q27 _ _ _
     (@Tropic.spot_intro q9 _ 6 q17 29 rfl rfl) _ _ q32 q65 q153 :); have q238 := (fun (q166 : ¬Tropic.Good q9 false false q24) => have q169 := (fun (q167 : Tropic.Good q9 false false q16) => q166
     (Tropic.Step.prod_left q9 q16 q17 q24 rfl q167) :); have q170 := (Tropic.Step.prod_nz q9 q16 q16 q20 (Tropic.Op.powTwo q9 q16) q169 q169 :); have q173 := (Tropic.Mag.ofMul _ _ _ _ q171 _ _ q171 _ _ q172
     (Tropic.Op.powTwo q9 q16) q170 :); have q174 := (Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q173) :); have q175 := (Tropic.Mag.ofUnit _ _ q27 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofMul q9 _ q20 _ q172 q5 _ q159 q23 _
     (@Tropic.spot_intro q9 _ 15 q23 29 (@Eq.refl (Hy ℝ) q23) rfl) (@Eq.refl (Hy ℝ) q23) (@Tropic.Step.prod_nz q9 q20 q5 q23 (@Eq.refl (Hy ℝ) q23) q170 q158))) :); have q178 := (Tropic.Mag.weak q9
     ({ base := 29, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q13) (Tropic.fork q9 2 (fun h => Scale.v polish) fun h => q10)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h =>
          Tropic.Step.cost q9 q10) fun h => Q 510000000) (Tropic.fork q9 6 (fun h => q17) fun h => q18))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q5) fun h => q19) (Tropic.fork q9 10 (fun h => q21) fun h => q22))
     (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => g.val) fun h => q16) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => q23) fun h => q24)))) }) q27 (Scale.v G) q23 (Tropic.Pack.spot (Nat.pow 29 15)) q177 q13
     (Tropic.Pack.spot (Nat.pow 29 1)) q32 q176 (Tropic.Step.prod_nz q9 q20 q5 q23 rfl q170 q158) q160 :); have q180 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q27 _ q13 _ q32 q18 _ (@Tropic.spot_intro q9 _ 7 q18 29 rfl rfl)
     (Classical.byContradiction q71) q14 q59) _ (Tropic.Mag.plus _ _ _ _ q178 _ q179) :); have q181 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q174 _ q175) _ q180 :); have q182 := (Tropic.Mag.times _ _ _ _
     (@Tropic.Mag.weak q9 _ q27 _ q13 _ q32 q16 _ q171 (@Tropic.X.G.lower q9 _ q16 (@XRTrop.val G _) (@Eq.refl Bool true) q169) q14 q160) 2 :); have q183 := (Tropic.Mag.plus _ _ _ _ q182 _ (@Tropic.Mag.ofUnit q9 _ q27 _
     (@Tropic.Mag.ofMul q9 _ q17 _ (@Tropic.spot_intro q9 _ 6 q17 29 rfl rfl) q17 _ (@Tropic.spot_intro q9 _ 6 q17 29 rfl rfl) q19 _ (@Tropic.spot_intro q9 _ 9 q19 29 rfl rfl) rfl (@Tropic.Step.prod_nz q9 q17 q17 q19 rfl q153 q153))) :);
     have q186 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q174 _ q175) _ (@Tropic.Mag.plus q9 _ q27 _ (@Tropic.Mag.weak q9 _ q27 _ q13 _ q32 q18 _ (@Tropic.spot_intro q9 _ 7 q18 29 rfl rfl)
     (Classical.byContradiction q71) q14 q59) _ q178) :); have q187 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q27 _ q13 _ q32 q16 _ q171 (@Tropic.X.G.lower q9 _ q16 (@XRTrop.val G _) (@Eq.refl Bool true) q169) q14 q160) _
     (@Tropic.Mag.ofUnit q9 _ q27 _ (@Tropic.Mag.ofMul q9 _ q16 _ q171 q17 _ (@Tropic.spot_intro q9 _ 6 q17 29 rfl rfl) q24 _ (@Tropic.spot_intro q9 _ 16 q24 29 rfl rfl) rfl q166)) :); have q192 := (fun (q185 : Tropic.Cmp q9 q26 q21 q24) =>
     have q188 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q27 _ (@Tropic.Mag.ofMul q9 _ q5 _ q159 q21 _ (@Tropic.spot_intro q9 _ 10 q21 29 rfl rfl) q22 _ (@Tropic.spot_intro q9 _ 11 q22 29 rfl rfl) rfl
     (@Tropic.Step.cmp_link q9 q26 q18 q22 (Classical.byContradiction q113) q114))) _ (@Tropic.Mag.plus q9 _ q27 _ (@Tropic.Mag.weak q9 _ q27 q26 q18 _ (@Tropic.spot_intro q9 _ 7 q18 29 rfl rfl) q22 _
     (@Tropic.spot_intro q9 _ 11 q22 29 rfl rfl) (Classical.byContradiction q113) q114 (Tropic.Mag.leftMark _ _ _ _ q28)) _ (@Tropic.Mag.weak q9 _ q27 q26 q21 _ (@Tropic.spot_intro q9 _ 10 q21 29 rfl rfl) q24 _
     (@Tropic.spot_intro q9 _ 16 q24 29 rfl rfl) q185 q151 (Tropic.Mag.leftMark _ _ _ _ q28))) :); have q189 := (Tropic.Mag.plus _ _ _ _ q186 _ (Tropic.Mag.plus _ _ _ _ q187 _ q188) :); have q190 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q9 _ 6 q17 29 rfl rfl) _ _ q32 q65 q153 _ q189 (@Tropic.checked q9 _ _ 29 rfl (@Eq.refl Bool true)) :); have q191 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q42) q190 :);
     (Tropic.Mag.finish _ _ q191 :) :); have q204 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q197 q192) q203 :); have q229 := (fun (q184 : ¬Tropic.Cmp q9 q26 q21 q19) =>
     have q221 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q216 q184) q220 :); have q227 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q204 q221 q226) q83 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q113) q114 (Tropic.Step.prod_right _ q5 _ q22 rfl q227) :) :); have q232 := (Tropic.Mag.weak _ _ _ _ _ _ q230 _ _ q231 (Classical.byContradiction q229) q151 (Tropic.Mag.leftMark _ _ _ _ q28) :);
     have q233 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q27 q26 q18 _ (@Tropic.spot_intro q9 _ 7 q18 29 rfl rfl) q22 _ (@Tropic.spot_intro q9 _ 11 q22 29 rfl rfl) (Classical.byContradiction q113) q114
     (Tropic.Mag.leftMark _ _ _ _ q28)) _ q232 :); have q234 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q27 _ (@Tropic.Mag.ofMul q9 _ q5 _ q159 q21 _ (@Tropic.spot_intro q9 _ 10 q21 29 rfl rfl) q22 _
     (@Tropic.spot_intro q9 _ 11 q22 29 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q26 q18 q22 (Classical.byContradiction q113) q114))) _ q233 :); have q235 := (Tropic.Mag.plus _ _ _ _ q181 _ (Tropic.Mag.plus _ _ _ _ q183 _ q234) :);
     have q236 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 6 q17 29 rfl rfl) _ _ q32 q65 q153 _ q235 (@Tropic.checked q9 _ _ 29 rfl (@Eq.refl Bool true)) :); have q237 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q36 q42) q236 :); (Tropic.Mag.finish _ _ q237 :) :); have q240 := (fun (q165 : Tropic.Cmp q9 q26 q21 q24) => Tropic.Step.cmp_link _ _ _ _ q165 q151 (Classical.byContradiction q238) :);
     have q241 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q197 q240) q203 :); have q245 := (fun (q164 : ¬Tropic.Cmp q9 q26 q21 q19) => have q242 := (Tropic.X.D.plus _ _ _ _ _ _ q241
     (@Tropic.X.D.negate q9 _ q21 _ _ (@Tropic.X.D.small q9 _ q21 _ q19 _ q216 q164) q220) q226 :); have q243 := (Tropic.Step.prod_right _ q5 _ q22 rfl (Tropic.X.D.donePos _ _ _ _ q242 q83) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q113) q114 q243 :) :); have q246 := (Tropic.Mag.weak _ _ _ _ _ _ q230 _ _ q231 (Classical.byContradiction q245) q151 (Tropic.Mag.leftMark _ _ _ _ q28) :); have q247 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q9 _ q27 q26 q18 _ (@Tropic.spot_intro q9 _ 7 q18 29 rfl rfl) q22 _ (@Tropic.spot_intro q9 _ 11 q22 29 rfl rfl) (Classical.byContradiction q113) q114 (Tropic.Mag.leftMark _ _ _ _ q28)) _ q246 :);
     have q248 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q155 _ q162) _ (Tropic.Mag.plus _ _ _ _ q163 _ q247) :); have q249 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 6 q17 29 rfl rfl) _ _ q32 q65 q153 _ q248
     (@Tropic.checked q9 _ _ 29 rfl (@Eq.refl Bool true)) :); have q250 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q42) q249 :); (Tropic.Mag.finish _ _ q250 :)
   exact Classical.byContradiction q251)

theorem distance (k : d.Expense e L) (g : Gain) (t u) :
    ((g.on (e.tok t)).d2 (g.on (e.tok u))).val ≤ₐ[polish.v]
      L * ((g.on (d.tok t)).d2 (g.on (d.tok u))).val := by
  have h : g.val^2 * ((e.tok t).d2 (e.tok u)).val ≤ₐ[polish.v]
      g.val^2 * (L * ((d.tok t).d2 (d.tok u)).val) := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := g.val ^ 2
     let q3 := Scale.R.val (Ray.d2 (e.tok t) (e.tok u))
     let q4 := q2 * q3
     let q5 := Scale.R.val (Ray.d2 (d.tok t) (d.tok u))
     let q6 := L * q5
     let q7 := q2 * q6
     have q8 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
     have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
     let q11 := Q 509000000
     let q12 := Tropic.Step.one q10
     have q13 := @Iff.mp _ (¬Tropic.Cmp q10 q11 (Q 510000000) q12) (@Iff.refl _) (Q_gap q8)
     have q14 := Tropic.Step.cmp_link q10 (Scale.v G) (Q 510000000) q12 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13)
     let q16 := Tropic.Step.zero q10
     have q18 := fun (q15 : Tropic.Good q10 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q10 true true q11) (Tropic.Op.ltNot q10 q16 q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q10 q11 true q15)
     let q19 := q3 - q6
     let q20 := max q19 0
     let q21 := q4 - q7
     let q22 := max q21 0
     let q23 := Tropic.Op.mul q10 q2 q20
     have q24 := Tropic.spot_intro q10 ({ base := 19, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q20)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => g.val) fun h => q2)
       (Tropic.fork q10 5 (fun h => q22) fun h => q23)) }) 1 q11 19 rfl rfl
     have q25 := Tropic.spot_intro q10 ({ base := 19, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q20)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => g.val) fun h => q2)
       (Tropic.fork q10 5 (fun h => q22) fun h => q23)) }) 0 q12 19 rfl rfl
     let q26 := Tropic.Step.two q10
     let q27 := Tropic.Mag.join q10 q26 (Scale.v polish)
     have q28 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q10 q27)
     have q29 := Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q25 (And.right (QS_cmp 509000000)) q18 q28
     have q30 := @Iff.mp _ (¬Tropic.Cmp q10 q26 q11 q12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q31 := Tropic.checked q10 ({ base := 19, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q20)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => g.val) fun h => q2)
       (Tropic.fork q10 5 (fun h => q22) fun h => q23)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) 19 rfl rfl
     have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q24 q30 q14 _ q29 q31
     let q36 := Tropic.Op.sub q10 q22 q16
     have q39 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q22 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10))))
     have q40 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10)) _ (Tropic.Op.subRow q10 q22 q16) (Tropic.X.NF.atom q10 q22) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16) q39
     have q45 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10))
     have q46 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) g.val _ _ _ 1 1 q45
     have q47 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
     have q48 := Tropic.X.NF.mul _ g.val g.val q2 _ _ _ (Tropic.Op.powTwo q10 g.val) (Tropic.X.NF.atom q10 g.val) (Tropic.X.NF.atom q10 g.val) q47
     let q49 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) g.val (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10)))
     let q50 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10))
     have q51 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q50
     have q52 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) g.val _ _ _ 2 q51
     have q53 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
     have q54 := Tropic.X.NF.mul q10 q2 q3 q4 q49 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q50) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
       (fixed ℝ)) (Tropic.X.NF.setup q10) g.val (nat_lit 2) q50)) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4) q48 (Tropic.X.NF.atom q10 q3) q53
     let q55 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10))
     let q56 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) L (nat_lit 1) q55
     let q57 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q56
     have q58 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q55
     have q59 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) L _ _ _ 1 q58
     have q60 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
     have q61 := Tropic.X.NF.mul q10 L q5 q6 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) L (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
       (Tropic.X.NF.setup q10)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q55) q57 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6) (Tropic.X.NF.atom q10 L) (Tropic.X.NF.atom q10 q5) q60
     have q62 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q56
     have q63 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) g.val _ _ _ 2 q62
     have q64 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
     have q65 := Tropic.X.NF.mul q10 q2 q6 q7 q49 q57 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) g.val (nat_lit 2) q56)) (@Eq.refl (NSA.Obj.El
       (fixed ℝ)) q7) q48 q61 q64
     have q66 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) g.val (nat_lit 2) q56) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q67 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) g.val
       (nat_lit 2) q50))
     have q68 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q66 q67
     have q69 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q4 q7) q54 q65 q68
     have q70 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) g.val (nat_lit 2) q56) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q71 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) g.val (nat_lit 2) q50) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q72 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q71 q39
     have q73 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q22 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10))))
     have q74 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q70 q72 q73
     have q75 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q22 q21) (Tropic.X.NF.atom q10 q22) q69 q74
     have q80 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10))
     have q81 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q22 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10))) (⟨1, 0, 0⟩)
       (⟨0, 1, 0⟩) rfl
     have q82 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q81 q71 q80
     have q83 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q70 q82 q80
     have q85 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q86 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q50)
     have q87 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q85 q86
     have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q3 q6) (Tropic.X.NF.atom q10 q3) q61 q87
     have q89 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q90 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q91 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q20 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10))
     have q92 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q91)
     have q93 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q90 q92
     have q94 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q91)
     have q95 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q93 q89 q94
     have q96 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q20 q19) (Tropic.X.NF.atom q10 q20) q88 q95
     have q97 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q91
     have q98 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) g.val _ _ _ 2 q97
     have q99 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 rfl
     have q100 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) g.val
       (nat_lit 2) q56)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) g.val (nat_lit 2) q91))
     have q101 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q64 q99 q100
     have q102 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q52 rfl
     have q103 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre
       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) g.val (nat_lit 2) q56)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) g.val
       (nat_lit 2) q91))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) g.val (nat_lit 2) q50))
     have q104 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q101 q102 q103
     have q105 := Tropic.X.NF.mul _ q2 _ (Tropic.Op.mul q10 q2 (Tropic.Op.sub q10 q20 q19)) _ _ _ rfl q48 q96 q104
     have q106 := Tropic.Step.square q10 g.val q2 (Tropic.Op.powTwo q10 g.val)
     have q107 := Tropic.Step.prod_sign q10 q2 (Tropic.Op.sub q10 q20 q19) (Tropic.Op.mul q10 q2 (Tropic.Op.sub q10 q20 q19)) rfl false false q106 (Tropic.Op.maxX q10 q19 q16)
     have q109 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) g.val (nat_lit 2) q91) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q110 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) g.val
       (nat_lit 2) q56))
     have q111 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q109 q110
     have q112 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) g.val
       (nat_lit 2) q56)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) g.val (nat_lit 2) q50))
     have q113 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q111 q112
     have q115 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) g.val (nat_lit 2) q50) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q116 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q22 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10))))
     have q117 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q115 q116
     have q118 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q22 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10))))
     have q119 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q66 q117 q118
     have q120 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q22 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10))) (⟨0, 1, 0⟩)
       (⟨1, 0, 0⟩) rfl
     have q129 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q27 _ (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofOne q10 _ _ q25))) 2
     have q133 := Tropic.spot_intro q10 ({ base := 19, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q20)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => g.val) fun h => q2)
       (Tropic.fork q10 5 (fun h => q22) fun h => q23)) }) 3 g.val 19 rfl rfl
     have q134 := Tropic.spot_intro q10 ({ base := 19, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q12) (Tropic.fork q10 1 (fun h => q11) fun h => q20)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => g.val) fun h => q2)
       (Tropic.fork q10 5 (fun h => q22) fun h => q23)) }) 4 q2 19 rfl rfl
     have q147 := fun (q1 : ¬AlmostLE (Scale.v polish) q4 q7) => have q38 := (fun (q37 : ¬Tropic.Cmp q10 (Scale.v polish) q12 q22) => q1 (@Iff.mpr _ _ (@Iff.refl _) q37) :); have q43 := (fun (q35 : ¬Tropic.Cmp q10 q26 q22 q36) =>
       have q41 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q40 q35) (Tropic.X.NF.atom q10 q22) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q14 q41 :) :);
       have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q14 :); have q78 := (fun (q76 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 q22 q21)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q44
       (Tropic.Op.maxComp q10 q21 q16 q76) :); have q79 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q78) :); have q84 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q75 q79) q83 :); have q126 := (fun
       (q34 : ¬Tropic.Cmp q10 q26 q22 q23) => have q108 := (Tropic.X.D.small _ true _ true _ _ (@Tropic.X.NF.mul q10 q2 q20 q23 q49 _ _ rfl q48 (Tropic.X.NF.atom q10 q20) q99) q34 :); have q114 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.good _ _ q22 false _ _ q105 q107) (Tropic.X.D.negate _ _ _ _ _ q108 q109) q113 :); have q121 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q84 q114 q119) (Tropic.X.NF.atom q10 q22) q120 :);
       have q122 := (Tropic.X.D.good _ _ q36 _ _ (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q10) q22 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
       (fixed ℝ)) (Tropic.X.NF.setup q10)))) (Tropic.X.NF.atom q10 q22) q121 :); have q123 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q122 q81) q40 q120 :); have q124 := (Tropic.Step.sign_zero _ q36
       (Tropic.Op.maxY q10 q21 q16) q123 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q44 q124 :) :); have q128 := (fun (q33 : Tropic.Good q10 false false q20) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q126) q44 (Tropic.Step.prod_right q10 q2 q20 q23 rfl q33) :); have q132 := (fun (q130 : Tropic.Good q10 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q126) q44
       (Tropic.Step.prod_left q10 q2 q20 q23 rfl q130) :); have q135 := (Tropic.Mag.ofMul _ _ _ _ q133 _ _ q133 _ _ q134 (Tropic.Op.powTwo q10 g.val) q132 :); have q136 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q135) _
       (@Tropic.Mag.weak q10 _ q27 _ q12 _ q25 q22 _ (@Tropic.spot_intro q10 _ 5 q22 19 rfl rfl) (Classical.byContradiction q38) q14 q28) :); have q140 := (fun (q137 : Tropic.Good q10 false false g.val) =>
       have q138 := (Tropic.Step.prod_left q10 g.val g.val q2 (Tropic.Op.powTwo q10 g.val) q137 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q126) q44 (Tropic.Step.prod_left q10 q2 q20 q23 rfl q138) :) :);
       have q141 := (Tropic.Mag.weak _ _ _ _ _ _ q133 _ _ q25 (And.right (cost g)) q140 q28 :); have q142 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q27 _ (@Tropic.Mag.ofMul q10 _ q2 _ q134 q20 _
       (@Tropic.spot_intro q10 _ 2 q20 19 rfl rfl) q23 _ (@Tropic.spot_intro q10 _ 6 q23 19 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q26 q22 q23 (Classical.byContradiction q126) q44))) _ (@Tropic.Mag.weak q10 _ q27 q26 q22 _
       (@Tropic.spot_intro q10 _ 5 q22 19 rfl rfl) q23 _ (@Tropic.spot_intro q10 _ 6 q23 19 rfl rfl) (Classical.byContradiction q126) q44 (@Tropic.Mag.leftMark q10 q27 q26 _ (Tropic.Mag.rootMark q10 q27))) :);
       have q143 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q141 2) _ q142 :); have q144 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q129 _ q136) _ q143 :); have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q10 _ 2 q20 19 rfl rfl) _ _ q25 (@Iff.mp _ _ (@Iff.refl _) (@d2 G qi1 κ C E H qi2 μ B D d e L k t u)) q128 _ q144 (@Tropic.checked q10 _ _ 19 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q145) :)
     exact Classical.byContradiction q147)
  rw [mul_left_comm _ L] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (Ray.d2 (on g (e.tok t)) (on g (e.tok u)))
   let q3 := Scale.R.val (Ray.d2 (on g (d.tok t)) (on g (d.tok u)))
   let q4 := L * q3
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := g.val ^ 2
   let q9 := Scale.R.val (Ray.d2 (d.tok t) (d.tok u))
   let q10 := q3 - q8 * q9
   let q12 := q2 - q4
   let q13 := max q12 0
   let q14 := Tropic.Op.mul q7 L q10
   let q16 := Tropic.Step.two q7
   let q17 := Tropic.Op.sub q7 q13 (Tropic.Step.zero q7)
   let q19 := Tropic.Step.one q7
   have q21 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
   have q22 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509000000) (Q 510000000) q19) (@Iff.refl _) (Q_gap q21)
   have q23 := Tropic.Step.cmp_link q7 (Scale.v G) (Q 510000000) q19 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q22)
   have q24 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
   have q25 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q13 (nat_lit 1)
     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
   have q26 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)) _ (Tropic.Op.subRow q7 q13 (Tropic.Step.zero q7)) (Tropic.X.NF.atom q7 q13) q24 q25
   let q31 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) L (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))
   let q32 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))
   let q33 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q32
   let q34 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) L (nat_lit 1) q32)
   have q35 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q32
   have q36 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) L _ _ _ 1 q35
   have q37 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
   have q38 := Tropic.X.NF.mul q7 L q3 q4 q31 q33 q34 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4) (Tropic.X.NF.atom q7 L) (Tropic.X.NF.atom q7 q3) q37
   have q39 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) L (nat_lit 1) q32) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q40 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1)
     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
   have q41 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q39 q40
   have q42 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q2 q4) (Tropic.X.NF.atom q7 q2) q38 q41
   have q43 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩)
     (⟨1, 0, 0⟩) rfl
   have q44 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) L (nat_lit 1) q32) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q45 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q44 q25
   have q46 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q13 (nat_lit 1)
     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
   have q47 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q43 q45 q46
   have q48 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q13 q12) (Tropic.X.NF.atom q7 q13) q42 q47
   have q54 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))
   have q55 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩)
     (⟨0, 1, 0⟩) rfl
   have q56 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q55 q44 q54
   have q57 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q43 q56 q54
   let q60 := Scale.R.val (Ray.d2 (e.tok t) (e.tok u))
   let q61 := q8 * q60
   let q62 := q8 * q9
   let q63 := L * q62
   let q64 := max (q61 - q63) 0
   let q65 := q2 - q61
   have q66 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q19) fun h => q13)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => L) fun h => q14) (Tropic.fork q7 5
     (fun h => q64) fun h => q65)) }) 5 q64 13 rfl rfl
   have q67 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q19) fun h => q13)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => L) fun h => q14) (Tropic.fork q7 5
     (fun h => q64) fun h => q65)) }) 1 q19 13 rfl rfl
   have q68 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v polish) q19 q64) (@Iff.refl _) h
   have q70 := Tropic.checked q7 ({ base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q19) fun h => q13)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => L) fun h => q14) (Tropic.fork q7 5
     (fun h => q64) fun h => q65)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q74 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩)
     (⟨0, 1, 0⟩) rfl
   have q75 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q13 (nat_lit 1)
     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64 (nat_lit 1)
     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
   have q76 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre
     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
     (fixed ℝ)) (Tropic.X.NF.setup q7) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
     (Tropic.X.NF.setup q7) L (nat_lit 1) q32))
   have q77 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q75 q76
   have q78 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1)
     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
     (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
     (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
     (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) L (nat_lit 1) q32)))
   have q79 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q77 q78
   have q81 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))
   have q82 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) g.val _ _ _ 1 1 q81
   have q83 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
   have q84 := Tropic.X.NF.mul _ g.val g.val q8 _ _ _ (Tropic.Op.powTwo q7 g.val) (Tropic.X.NF.atom q7 g.val) (Tropic.X.NF.atom q7 g.val) q83
   let q85 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) g.val (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))
   let q86 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q60 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))
   let q87 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) g.val (nat_lit 2) q86
   have q88 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q86
   have q89 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) g.val _ _ _ 2 q88
   have q90 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
   have q91 := Tropic.X.NF.mul q7 q8 q60 q61 q85 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q86) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q87) (@Eq.refl (NSA.Obj.El
     (fixed ℝ)) q61) q84 (Tropic.X.NF.atom q7 q60) q90
   let q92 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))
   let q93 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) g.val (nat_lit 2) q92
   let q94 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q93
   have q95 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q92
   have q96 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) g.val _ _ _ 2 q95
   have q97 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
   have q98 := Tropic.X.NF.mul q7 q8 q9 q62 q85 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q92) q94 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q62) q84 (Tropic.X.NF.atom q7 q9) q97
   let q99 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) L (nat_lit 1) q93
   have q100 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q93
   have q101 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) L _ _ _ 1 q100
   have q102 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
   have q103 := Tropic.X.NF.mul q7 L q62 q63 q31 q94 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q99) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q63) (Tropic.X.NF.atom q7 L) q98 q102
   have q104 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q105 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q87)
   have q106 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q104 q105
   have q107 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q61 q63) q91 q103 q106
   have q108 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q109 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q110 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64 (nat_lit 1)
     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
   have q111 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q109 q110
   have q112 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q111 q108 q110
   have q113 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q64 (q61 - q63)) (Tropic.X.NF.atom q7 q64) q107 q112
   have q114 := Tropic.X.D.good _ true q13 false _ _ q113 (@Tropic.Op.maxX q7 _ _)
   have q119 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q108 q40
   have q120 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q2 q61) (Tropic.X.NF.atom q7 q2) q91 q119
   have q122 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩)
     (⟨0, 1, 0⟩) rfl
   have q123 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q122 q108 q54
   have q124 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q125 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q33
   have q126 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q124 q125
   have q127 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q62) (Tropic.X.NF.atom q7 q3) q98 q126
   have q128 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q101 rfl
   have q129 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q99) q34
   have q130 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q128 q37 q129
   have q131 := Tropic.X.NF.mul q7 L q10 q14 q31 (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q93) q33) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ))
     (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q99) q34) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14) (Tropic.X.NF.atom q7 L) q127 q130
   have q132 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1)
     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q99) q34)
   have q133 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre
     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
     (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q99) q34)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q87)
   have q134 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q132 q133
   have q136 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64 (nat_lit 1)
     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) q34
   have q137 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q111 q136
   have q138 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1)
     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
     (fixed ℝ)) (Tropic.X.NF.setup q7) q64 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) q34)
   have q139 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q137 q138
   have q140 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre
     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
     (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) q34))
   have q141 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q139 q108 q140
   have q142 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩)
     (⟨1, 0, 0⟩) rfl
   have q143 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q13 (nat_lit 1)
     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
   have q144 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q142 q143
   have q145 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q13 (nat_lit 1)
     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))))
   have q146 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q144 q39 q145
   have q147 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q122 q146 q143
   have q149 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩)
     (⟨1, 0, 0⟩) rfl
   have q164 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q19) fun h => q13)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => L) fun h => q14) (Tropic.fork q7 5
     (fun h => q64) fun h => q65)) }) 3 L 13 rfl rfl
   have q165 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q19) fun h => q13)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => L) fun h => q14) (Tropic.fork q7 5
     (fun h => q64) fun h => q65)) }) 0 q10 13 rfl rfl
   have q166 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q19) fun h => q13)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => L) fun h => q14) (Tropic.fork q7 5
     (fun h => q64) fun h => q65)) }) 4 q14 13 rfl rfl
   have q171 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v polish) q19 q10) (@Iff.refl _) (@both_d _ qi1 κ C E d g t u)
   have q172 := Tropic.checked q7 ({ base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q19) fun h => q13)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => L) fun h => q14) (Tropic.fork q7 5
     (fun h => q64) fun h => q65)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))))) 13 rfl rfl
   have q174 := fun (q1 : ¬AlmostLE (Scale.v polish) q2 q4) => have q20 := (fun (q18 : ¬Tropic.Cmp q7 (Scale.v polish) q19 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q29 := (fun (q15 : ¬Tropic.Cmp q7 q16 q13 q17) =>
     have q27 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q26 q15) (Tropic.X.NF.atom q7 q13) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23 q27 :) :); have q30 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q20) q23 :); have q52 := (fun (q49 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q13 q12)) => have q50 := (Tropic.Op.maxComp q7 q12 (Tropic.Step.zero q7) q49 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q29) q30 q50 :) :); have q53 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q52) :); have q58 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q13 _ _ _ q48 q53) q57 :); have q72 := (fun
     (q59 : Tropic.Cmp q7 q16 q13 q64) => have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ _ _ q19 _ q67 q13 _ (@Tropic.spot_intro q7 _ 2 q13 13 rfl rfl) (Classical.byContradiction q20) q23 (@Tropic.Mag.rootMark q7 _)) _
     (@Tropic.Mag.weak q7 _ _ q16 q13 _ (@Tropic.spot_intro q7 _ 2 q13 13 rfl rfl) q64 _ q66 q59 q30 (@Tropic.Mag.twoMark q7 _)) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ q66 _ _ q67 q68
     (Tropic.Step.cmp_link _ _ _ _ q59 q30) _ q69 q70 :); (Tropic.Mag.finish _ _ q71 :) :); have q73 := (Tropic.X.D.small q7 true q13 true q64 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre
     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q64 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Tropic.X.NF.atom q7 _) q72 :); have q80 := (Tropic.X.D.plus _ _ _ _ _ _ q58
     (Tropic.X.D.negate _ _ _ _ _ q73 q74) q79 :); have q118 := (fun (q115 : Tropic.Promo q7 true q13 q65) => have q116 := (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.promo_cmp _ _ _ _ q115) q30 :);
     have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 6 q65 13 rfl rfl) _ _ q67 (@Iff.mp _ _ (@Iff.refl _) (@both_d H qi2 μ B D e g t u)) q116 _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.weak q7 _ _ _ q19 _ q67 q13 _
     (@Tropic.spot_intro q7 _ 2 q13 13 rfl rfl) (Classical.byContradiction q20) q23 (@Tropic.Mag.rootMark q7 _)) _ (@Tropic.Mag.weak q7 _ _ q16 q13 _ (@Tropic.spot_intro q7 _ 2 q13 13 rfl rfl) q65 _
     (@Tropic.spot_intro q7 _ 6 q65 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q115) q30 (@Tropic.Mag.twoMark q7 _))) (@Tropic.checked q7 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :); have q121 := (Tropic.X.D.lack q7 q13 true q65
     (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps
     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q87)) q120 q118 :); have q155 := (fun (q11 : ¬Tropic.Promo q7 false q13 q14) =>
     have q135 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q121 q123) (Tropic.X.D.lack _ _ _ _ _ q131 q11) q134 :); have q148 := (Tropic.X.D.plus _ _ _ _ _ _ q80 (Tropic.X.D.plus _ _ _ _ _ _ q114 q135 q141) q147 :);
     have q150 := (Tropic.X.D.doneNeg _ _ _ _ _ q148 (Tropic.X.NF.atom q7 q13) q149 :); have q151 := (Tropic.X.D.good _ _ q17 _ _ (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
     (fixed ℝ)) (Tropic.X.NF.setup q7) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q7)))) (Tropic.X.NF.atom q7 q13) q150 :); have q152 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q151 q55) q26 q149 :); have q153 := (Tropic.Step.sign_zero _ q17 (Tropic.Op.maxY q7 q12 (Tropic.Step.zero q7)) q152 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q30 q153 :) :);
     have q156 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q155) :); have q158 := (fun (q5 : Tropic.Good q7 false false q10) => Tropic.Step.cmp_link _ q16 _ _ q156 q30 (Tropic.Step.prod_right q7 L q10 q14 rfl q5) :);
     have q159 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofOne q7 _ _ q67))) _ (@Tropic.Mag.weak q7 _ _ _ q19 _ q67 q13 _ (@Tropic.spot_intro q7 _ 2 q13 13 rfl rfl)
     (Classical.byContradiction q20) q23 (@Tropic.Mag.rootMark q7 _)) :); have q162 := (fun (q160 : Tropic.Good q7 false false L) => Tropic.Step.cmp_link _ q16 _ _ q156 q30 (Tropic.Step.prod_left q7 L q10 q14 rfl q160) :);
     have q163 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 3 L 13 rfl rfl) _ _ q67 (@mild _ qi1 _ _ _ _ qi2 _ _ _ _ _ _ k) q162 (Tropic.Mag.rootMark q7 (Scale.v polish)) :);
     have q167 := (Tropic.Mag.ofMul _ _ _ _ q164 _ _ q165 _ _ q166 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14) (Tropic.Step.cmp_link _ q16 _ _ q156 q30) :); have q168 := (Tropic.Mag.weak _ _ _ q16 _ _
     (@Tropic.spot_intro q7 _ 2 q13 13 rfl rfl) _ _ q166 q156 q30 (Tropic.Mag.twoMark q7 (Scale.v polish)) :); have q169 := (Tropic.Mag.ofUnit q7
     ({ base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => q19) fun h => q13)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => L) fun h => q14) (Tropic.fork q7 5 (fun h => q64) fun h => q65)) })
     (Scale.v polish) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q167 :); have q170 := (Tropic.Mag.plus _ _ _ _ q163 _
     (Tropic.Mag.plus _ _ _ _ q169 _ q168) :); have q173 := (Tropic.Mag.forceOut _ _ _ _ _ _ q165 _ _ q67 q171 q158 _ (Tropic.Mag.plus _ _ _ _ q159 _ q170) q172 :); (Tropic.Mag.finish _ _ q173 :)
   exact Classical.byContradiction q174)

private def excessCurve (G : Scale) [Deep G] (g : Gain) (b : ℝˢ) : Curve G where
  run x := peeling G b (g.curve G x)
  mono := (peeling G b).mono.comp (g.curve G).mono
  mod _ m := (peeling G b).mod ((g.curve G).mod m)
  legal := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Curve.legal_run J) (legal_auto (peeling G b) J)) (Plot.app (Plot.app (Curve.legal_run J) (legal_auto (curve g G) J)) ‹Plot x›)

private theorem excess_energy (X : E.Ray) (g : Gain) (b) :
    burn (g.on X) b = (X.bend (excessCurve G g b)).energy := by
  unfold burn; (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.pair (Obj.Flag.rescore (Obj.Flag.rescore (X.val w) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal) (peeling G b).run (peeling G b).mono (peeling G b).mod
                  (peeling G b).legal) (Obj.Flag.rescore (Obj.Flag.rescore (X.val w) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal) (peeling G b).run (peeling G b).mono (peeling G b).mod
                  (peeling G b).legal) = Obj.Flag.pair (Obj.Flag.rescore (X.val w) (excessCurve G g b).run (excessCurve G g b).mono (excessCurve G g b).mod (excessCurve G g b).legal) (Obj.Flag.rescore (X.val w) (excessCurve G g b).run
                  (excessCurve G g b).mono (excessCurve G g b).mod (excessCurve G g b).legal) from (by
                   rename_i qi1
                   set_option backward.isDefEq.respectTransparency false in
                   have q1 := @Ray.stat_energy G κ C E (Ray.bend (on g X) (peeling G b))
                   have q2 := @Ray.stat_energy G κ C E (Ray.bend X (excessCurve G g b))
                   have q3 := @id (∀ (w : NSA.Obj.El E.Ω), Obj.Flag.pair ((Ray.bend (on g X) (peeling G b)).val w) ((Ray.bend (on g X) (peeling G b)).val w) = Obj.Flag.pair ((Ray.bend X (excessCurve G g b)).val w) ((Ray.bend X
                     (excessCurve G g b)).val w)) q0
                   exact Stat.same q1 q2 q3)); intro w; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (peeling G b).run ((curve g G).run x) * (peeling G b).run ((curve g G).run x) = (excessCurve G g b).run x * (excessCurve G g b).run x from (by
                                                            rename_i qi1
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (Obj.stageOf (X.val w) (X.val w))
                                                            have q2 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve g G)) (@Curve.mod G (curve g G)) (@Curve.legal G (curve g G))
                                                            have q3 := Obj.Stage.Eval.rescore q2 _ (@Curve.mono G (peeling G b)) (@Curve.mod G (peeling G b)) (@Curve.legal G (peeling G b))
                                                            have q4 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (excessCurve G g b)) (@Curve.mod G (excessCurve G g b)) (@Curve.legal G (excessCurve G g b))
                                                            have q5 := Obj.Stage.eq (Obj.Stage.Eval.pair q3 q3) (Obj.Stage.Eval.pair q4 q4)
                                                            exact Obj.Stage.finish _ q5 q0)); intros; rfl

theorem excess (k : d.Expense e L) (g : Gain) (t b) :
    (burn (g.on (e.tok t)) b).val ≤ₐ[polish.v] L * (burn (g.on (d.tok t)) b).val := by
  rw [excess_energy,excess_energy]
  exact k.energy _ rfl (by
    intro x m; dsimp [excessCurve,peeling,peel,Gain.curve]; (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1 _
                                                             let q2 := g.val * x
                                                             let q3 := |b| / 2
                                                             let q4 := q2 - q3
                                                             let q5 := max 0 q4
                                                             let q6 := q2 + q3
                                                             let q7 := min 0 q6
                                                             let q8 := q5 + q7
                                                             have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                                             let q12 := Tropic.Step.two q11
                                                             let q13 := Tropic.Step.zero q11
                                                             let q14 := Tropic.Op.sub q11 q13 q7
                                                             let q16 := Tropic.Op.sub q11 q5 q13
                                                             let q18 := Q 509000000
                                                             have q20 := fun (q17 : Tropic.Good q11 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q11 true true q18) (Tropic.Op.ltNot q11 q13 q18) (@And.left _ _ (@Q_large _))
                                                               (Tropic.Step.of_zero q11 q18 true q17)
                                                             let q21 := Scale.v polish
                                                             let q22 := Tropic.Step.one q11
                                                             have q23 := Tropic.Step.cmp_link q11 q21 q18 q22 (@And.right _ _ (@QS_cmp _)) q20
                                                             let q24 := Scale.R.val (Scale.res G q21)
                                                             let q27 := Tropic.Step.cost q11 q21
                                                             let q28 := q21 - q24
                                                             have q29 := Tropic.spot_intro q11 ({ base := 15, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q27) (Tropic.fork q11 1 (fun h =>
                                                                                                    Tropic.Step.cost q11 q24) fun h => q24)) (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q21) fun h => q22) (Tropic.fork q11 5 (fun h =>
                                                                                                    q18) fun h => q8))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => g.val) (Tropic.fork q11 8 (fun h => x) fun h => q2)) (Tropic.fork q11 11
                                                               (Tropic.fork q11 10 (fun h => q16) fun h => Q 510000000) (Tropic.fork q11 12 (fun h => q28) fun h => q14))) }) 4 q22 15 rfl rfl
                                                             have q30 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q29)
                                                             have q33 := fun (q31 : Tropic.Good q11 false false q27) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q31)
                                                             have q37 := Tropic.spot_intro q11 ({ base := 15, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q27) (Tropic.fork q11 1 (fun h =>
                                                                                                    Tropic.Step.cost q11 q24) fun h => q24)) (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q21) fun h => q22) (Tropic.fork q11 5 (fun h =>
                                                                                                    q18) fun h => q8))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => g.val) (Tropic.fork q11 8 (fun h => x) fun h => q2)) (Tropic.fork q11 11
                                                               (Tropic.fork q11 10 (fun h => q16) fun h => Q 510000000) (Tropic.fork q11 12 (fun h => q28) fun h => q14))) }) 5 q18 15 rfl rfl
                                                             have q39 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q18 q22) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                             have q40 := Tropic.checked q11 ({ base := 15, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q27) (Tropic.fork q11 1 (fun h => Tropic.Step.cost q11 q24)
                                                                                                 fun h => q24)) (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q21) fun h => q22) (Tropic.fork q11 5 (fun h => q18) fun h => q8)))
                                                                                                 (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => g.val) (Tropic.fork q11 8 (fun h => x) fun h => q2)) (Tropic.fork q11 11 (Tropic.fork q11 10
                                                               (fun h => q16) fun h => Q 510000000) (Tropic.fork q11 12 (fun h => q28) fun h => q14))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) 15 rfl rfl
                                                             have q42 := fun (q26 : Tropic.Cmp q11 q12 q27 q22) => have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 0 q27 15 rfl rfl) _ _ q29 q26 q33
                                                               (Tropic.Mag.rootMark q11 q12) :); have q35 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q30) _ q34 :); have q36 := (Tropic.Mag.forceMark _ _ _ _ _
                                                               (@Tropic.spot_intro q11 _ 0 q27 15 rfl rfl) _ q35 (@Tropic.checked q11 _ _ 15 rfl rfl) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ q29 (And.right
                                                               (QS_cmp 509000000)) q20 q36 :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q37 q39 q23 _ q38 q40 :); (Tropic.Mag.finish _ _ q41 :)
                                                             have q44 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                             have q45 := @Iff.mp _ (¬Tropic.Cmp q11 q18 (Q 510000000) q22) (@Iff.refl _) (Q_gap q44)
                                                             have q46 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 11 _ 15 rfl rfl) _ _ q29 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q45) (@Tropic.Mag.rightMark q11 _ q12 _
                                                               (@Tropic.Mag.rootMark q11 _))
                                                             have q47 := Tropic.spot_intro q11 ({ base := 15, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q27) (Tropic.fork q11 1 (fun h =>
                                                                                                    Tropic.Step.cost q11 q24) fun h => q24)) (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q21) fun h => q22) (Tropic.fork q11 5 (fun h =>
                                                                                                    q18) fun h => q8))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => g.val) (Tropic.fork q11 8 (fun h => x) fun h => q2)) (Tropic.fork q11 11
                                                               (Tropic.fork q11 10 (fun h => q16) fun h => Q 510000000) (Tropic.fork q11 12 (fun h => q28) fun h => q14))) }) 11 (Q 510000000) 15 rfl rfl
                                                             have q48 := @Iff.mp _ (¬Tropic.Cmp q11 q12 (Q 510000000) q22) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                             have q49 := Tropic.checked q11 ({ base := 15, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q27) (Tropic.fork q11 1 (fun h => Tropic.Step.cost q11 q24)
                                                                                                 fun h => q24)) (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q21) fun h => q22) (Tropic.fork q11 5 (fun h => q18) fun h => q8)))
                                                                                                 (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => g.val) (Tropic.fork q11 8 (fun h => x) fun h => q2)) (Tropic.fork q11 11 (Tropic.fork q11 10
                                                               (fun h => q16) fun h => Q 510000000) (Tropic.fork q11 12 (fun h => q28) fun h => q14))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) 15 rfl rfl
                                                             have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q47 q48 q23 _ q46 q49
                                                             have q52 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q12 q18) (Scale.v G))
                                                             have q53 := Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ q29 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.rightMark _ _ _ _ q52)
                                                             have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q47 q48 q23 _ q53 q49
                                                             have q55 := Tropic.Mag.joinOut _ _ _ _ q54 (@Tropic.Mag.forceOut q11 _ _ q18 q22 _ q29 _ _ q47 q45 q23 _ q53 q49)
                                                             have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 _ _ q12 q27 _ (@Tropic.spot_intro q11 _ 0 q27 15 rfl rfl) q21 _ (@Tropic.spot_intro q11 _ 3 q21 15 rfl rfl)
                                                               (Tropic.Step.cost_ub _ _ q42) q33 (@Tropic.Mag.leftMark q11 _ q12 q18 (@Tropic.Mag.leftMark q11 _ _ _ q52))) _ (@Tropic.Mag.weak q11 _ _ q18 q21 _
                                                               (@Tropic.spot_intro q11 _ 3 q21 15 rfl rfl) q22 _ q29 (@And.left _ _ (QS_cmp 509000000)) (@Tropic.Step.cmp_link q11 q12 q27 q21 (Tropic.Step.cost_ub _ _ q42) q33)
                                                               (@Tropic.Mag.rightMark q11 _ q12 q18 (@Tropic.Mag.leftMark q11 _ _ _ q52)))
                                                             have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ q30) _ q56
                                                             have q58 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q11 _ 0 q27 15 rfl rfl) _ q57 (@Tropic.checked q11 _ _ 15 rfl rfl)
                                                             have q59 := Tropic.spot_intro q11 ({ base := 15, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q27) (Tropic.fork q11 1 (fun h =>
                                                                                                    Tropic.Step.cost q11 q24) fun h => q24)) (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q21) fun h => q22) (Tropic.fork q11 5 (fun h =>
                                                                                                    q18) fun h => q8))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => g.val) (Tropic.fork q11 8 (fun h => x) fun h => q2)) (Tropic.fork q11 11
                                                               (Tropic.fork q11 10 (fun h => q16) fun h => Q 510000000) (Tropic.fork q11 12 (fun h => q28) fun h => q14))) }) 0 q27 15 rfl rfl
                                                             have q60 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q59 q58) _ (@Tropic.Mag.weak q11 _ _ q12 q21 _ (@Tropic.spot_intro q11 _ 3 q21 15 rfl rfl) q27 _ q59
                                                               (@Tropic.Step.cost_lb q11 q21) (@Tropic.Step.cmp_link q11 q12 q27 q21 (Tropic.Step.cost_ub _ _ q42) q33) (@Tropic.Mag.leftMark q11 _ q12 q18
                                                               (@Tropic.Mag.leftMark q11 _ _ _ q52)))
                                                             have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (Tropic.Mag.ofOne _ _ _ q29)) _ q60
                                                             have q64 := fun (q51 : ¬Tropic.Cmp q11 (Scale.v G) q21 q22) => have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q11 _ 3 q21 15 rfl rfl) q51 q23 _ q61
                                                               (@Tropic.checked q11 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q62) :)
                                                             have q65 := Tropic.Op.impApp _ _ (@Scale.res_approx G q21) (Classical.byContradiction q64)
                                                             have q66 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v G) q22 q28) (@Iff.refl _) q65
                                                             have q67 := Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.cost_ub _ _ q42) q33
                                                             have q68 := Tropic.spot_intro q11 ({ base := 15, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q27) (Tropic.fork q11 1 (fun h =>
                                                                                                    Tropic.Step.cost q11 q24) fun h => q24)) (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q21) fun h => q22) (Tropic.fork q11 5 (fun h =>
                                                                                                    q18) fun h => q8))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => g.val) (Tropic.fork q11 8 (fun h => x) fun h => q2)) (Tropic.fork q11 11
                                                               (Tropic.fork q11 10 (fun h => q16) fun h => Q 510000000) (Tropic.fork q11 12 (fun h => q28) fun h => q14))) }) 3 q21 15 rfl rfl
                                                             have q69 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 q12 (Scale.v G))
                                                             have q70 := Tropic.Mag.weak _ _ _ q12 _ _ q59 _ _ q68 (Tropic.Step.cost_ub _ _ q42) q33 (Tropic.Mag.leftMark _ _ _ _ q69)
                                                             have q75 := fun (q43 : Tropic.Cmp q11 q12 q21 q28) => have q71 := (Tropic.Mag.weak _ _ _ _ _ _ q68 _ _ (@Tropic.spot_intro q11 _ 12 q28 15 rfl rfl) q43 q67
                                                               (Tropic.Mag.leftMark _ _ _ _ q69) :); have q72 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ q30) _
                                                               (@Tropic.Mag.scaleLB q11 _ _ q21 _ q59)) _ (Tropic.Mag.plus _ _ _ _ q70 _ q71) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (@Tropic.spot_intro q11 _ 12 q28 15 rfl rfl) _ _ q29 q66 (Tropic.Step.cmp_link _ _ _ _ q43 q67) _ q72 (@Tropic.checked q11 _ _ 15 rfl rfl) :);
                                                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q73) :)
                                                             have q76 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
                                                               (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q77 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q21
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q78 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q76 q77
                                                             have q79 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q21 q24) (Tropic.X.NF.atom q11 q21) (Tropic.X.NF.atom q11 q24) q78
                                                             have q80 := Tropic.X.D.small q11 false q21 false q28 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                               (Hy ℝ) (Tropic.X.NF.setup q11) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                               (Hy ℝ) (Tropic.X.NF.setup q11) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))) q79 q75
                                                             have q82 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
                                                               (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q83 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q82 q77
                                                             have q86 := fun (q25 : ¬Tropic.Cmp q11 q12 q21 q24) => have q81 := (Tropic.X.D.small q11 false q21 false q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩)
                                                               (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (Tropic.X.NF.atom q11 q24) q25 :);
                                                               have q84 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q81 q80 q83) (Tropic.X.NF.atom q11 q21) :);
                                                               (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.cost_ub _ _ q42) q33 q84 :)
                                                             have q87 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q67
                                                             have q88 := Tropic.spot_intro q11 ({ base := 15, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q27) (Tropic.fork q11 1 (fun h =>
                                                                                                    Tropic.Step.cost q11 q24) fun h => q24)) (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q21) fun h => q22) (Tropic.fork q11 5 (fun h =>
                                                                                                    q18) fun h => q8))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => g.val) (Tropic.fork q11 8 (fun h => x) fun h => q2)) (Tropic.fork q11 11
                                                               (Tropic.fork q11 10 (fun h => q16) fun h => Q 510000000) (Tropic.fork q11 12 (fun h => q28) fun h => q14))) }) 2 q24 15 rfl rfl
                                                             have q89 := Tropic.spot_intro q11 ({ base := 15, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q27) (Tropic.fork q11 1 (fun h =>
                                                                                                    Tropic.Step.cost q11 q24) fun h => q24)) (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q21) fun h => q22) (Tropic.fork q11 5 (fun h =>
                                                                                                    q18) fun h => q8))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => g.val) (Tropic.fork q11 8 (fun h => x) fun h => q2)) (Tropic.fork q11 11
                                                               (Tropic.fork q11 10 (fun h => q16) fun h => Q 510000000) (Tropic.fork q11 12 (fun h => q28) fun h => q14))) }) 1 (Tropic.Step.cost q11 q24) 15 rfl rfl
                                                             let q90 := Tropic.Mag.join q11 q12 q24
                                                             have q91 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q90)
                                                             have q92 := Tropic.Mag.weak _ _ _ q12 _ _ q88 _ _ q89 (Tropic.Step.cost_lb q11 q24) q87 q91
                                                             have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 _ _ _ _ (@Tropic.spot_intro q11 _ 1 _ 15 rfl rfl) (@Tropic.Mag.rightMark q11 _ q12 _
                                                               (@Tropic.Mag.rootMark q11 _))) _ q92
                                                             have q94 := Tropic.Mag.plus _ _ _ _ q93 _ (@Tropic.Mag.plus q11 _ q90 _ (@Tropic.Mag.weak q11 _ q90 q12 q27 _ q59 q21 _ q68 (Tropic.Step.cost_ub _ _ q42) q33 q91) _
                                                               (@Tropic.Mag.weak q11 _ q90 q12 q21 _ q68 q24 _ q88 (Classical.byContradiction q86) q67 q91))
                                                             have q95 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q11 _ 0 _ 15 rfl rfl) _ q94 (@Tropic.checked q11 _ _ 15 rfl rfl)
                                                             have q96 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ q29 (And.right (QS_cmp 509000000)) q20 q95
                                                             have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q37 q39 q23 _ q96 q40
                                                             have q99 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) x (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
                                                             have q100 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) g.val _ _ _ 1 q99
                                                             have q101 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
                                                             let q102 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) g.val (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                                                               (Tropic.X.NF.setup q11) x (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q103 := Tropic.X.NF.mul q11 g.val x q2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) g.val (nat_lit 1)
                                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) x (nat_lit 1)
                                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) q102 rfl (Tropic.X.NF.atom q11 g.val) (Tropic.X.NF.atom q11 x) q101
                                                             have q104 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) g.val (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) x
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             let q106 := Tropic.Op.neg q11 b
                                                             have q107 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
                                                               (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q108 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|)
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q109 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q107 q108
                                                             have q110 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 (|b|) b) (Tropic.X.NF.atom q11 (|b|)) (Tropic.X.NF.atom q11 b) q109
                                                             have q111 := Tropic.X.D.good _ true q16 false _ _ q110 (Tropic.Op.maxX q11 b q106)
                                                             have q112 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
                                                             have q113 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (⟨0, 1, 3⟩) q112 rfl
                                                             have q114 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
                                                             have q115 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) q114 rfl
                                                             have q116 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) b
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|)
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q117 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q113 q115 q116
                                                             have q118 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) g.val
                                                               (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) x (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11)
                                                               (⟨0, 1, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q119 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 3⟩)
                                                               (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩)
                                                               (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) g.val (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) x (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                               (Tropic.X.NF.setup q11)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|) (nat_lit 1) (@Cash.Proof.eps
                                                               (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q120 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q118 q119
                                                             have q122 := Tropic.X.NF.sub _ q13 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) _ _ (Tropic.Op.negRow q11 b) rfl (Tropic.X.NF.atom q11 b) q107
                                                             have q123 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
                                                               (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q124 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q123 q108
                                                             have q125 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 (|b|) q106) (Tropic.X.NF.atom q11 (|b|)) q122 q124
                                                             have q126 := Tropic.X.D.good _ true q16 false _ _ q125 (Tropic.Op.maxY q11 b q106)
                                                             have q127 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) q112 rfl
                                                             have q128 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) b
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|)
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q129 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q127 q115 q128
                                                             have q130 := Tropic.Op.flipMul _ _ _ _ (Tropic.Op.divRow q11 (|b|) 2)
                                                             have q131 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q11 2)
                                                             have q132 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q114 rfl
                                                             have q133 := Tropic.X.NF.scale q11 (|b|) q3 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|) (nat_lit 1)
                                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|) (nat_lit 1)
                                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) 1 1 0 1 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q130 q131) (Tropic.X.NF.atom q11 (|b|)) q132
                                                             have q134 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
                                                               (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                             have q135 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q102
                                                             have q136 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q134 q135
                                                             have q137 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q2 q3) q103 q133 q136
                                                             have q138 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) g.val (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) x
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q139 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
                                                               (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                             have q140 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q5
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q141 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q139 q140
                                                             have q142 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q5
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q143 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q138 q141 q142
                                                             have q144 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q5 q4) (Tropic.X.NF.atom q11 q5) q137 q143
                                                             have q147 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11))
                                                             have q148 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
                                                               (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q149 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q148 q139 q147
                                                             have q150 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q138 q149 q147
                                                             have q152 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) b
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) q102
                                                             have q153 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
                                                               (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (⟨0, 1, 3⟩) rfl
                                                             have q154 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q5
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|)
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q155 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q153 q154
                                                             have q156 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 3⟩)
                                                               (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) q102) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11)
                                                               (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                               (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                               (Tropic.X.NF.setup q11)))))
                                                             have q157 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q152 q155 q156
                                                             have q159 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
                                                               (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                                             have q160 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q159 q138 q147
                                                             have q161 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
                                                               (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                                             have q162 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q5
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q163 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q161 q162
                                                             have q164 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q5
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q165 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q160 q163 q164
                                                             have q166 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) _ (Tropic.Op.subRow q11 q5 q13) (Tropic.X.NF.atom q11 q5) rfl q140
                                                             have q167 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
                                                               (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q173 := Tropic.spot_intro q11 ({ base := 15, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q27) (Tropic.fork q11 1 (fun h =>
                                                                                                     Tropic.Step.cost q11 q24) fun h => q24)) (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q21) fun h => q22) (Tropic.fork q11 5 (fun h =>
                                                                                                     q18) fun h => q8))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => g.val) (Tropic.fork q11 8 (fun h => x) fun h => q2))
                                                               (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q16) fun h => Q 510000000) (Tropic.fork q11 12 (fun h => q28) fun h => q14))) }) 7 g.val 15 rfl rfl
                                                             have q174 := Tropic.spot_intro q11 ({ base := 15, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q27) (Tropic.fork q11 1 (fun h =>
                                                                                                     Tropic.Step.cost q11 q24) fun h => q24)) (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q21) fun h => q22) (Tropic.fork q11 5 (fun h =>
                                                                                                     q18) fun h => q8))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => g.val) (Tropic.fork q11 8 (fun h => x) fun h => q2))
                                                               (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q16) fun h => Q 510000000) (Tropic.fork q11 12 (fun h => q28) fun h => q14))) }) 8 x 15 rfl rfl
                                                             have q175 := Tropic.spot_intro q11 ({ base := 15, env := Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q27) (Tropic.fork q11 1 (fun h =>
                                                                                                     Tropic.Step.cost q11 q24) fun h => q24)) (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q21) fun h => q22) (Tropic.fork q11 5 (fun h =>
                                                                                                     q18) fun h => q8))) (Tropic.fork q11 9 (Tropic.fork q11 7 (fun h => g.val) (Tropic.fork q11 8 (fun h => x) fun h => q2))
                                                               (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => q16) fun h => Q 510000000) (Tropic.fork q11 12 (fun h => q28) fun h => q14))) }) 9 q2 15 rfl rfl
                                                             have q180 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q11 q90)
                                                             have q192 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
                                                               (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q193 := Tropic.X.NF.sub _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) _ _ (Tropic.Op.subRow q11 q13 q7) (@Eq.refl (Hy ℝ) q13) (Tropic.X.NF.atom q11 q7) q192
                                                             have q195 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q5
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q7
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q215 := Tropic.X.D.good _ true q14 false _ _ q110 (Tropic.Op.maxX q11 b q106)
                                                             have q216 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q102 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) b
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q217 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 3⟩)
                                                               (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) q102) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11)
                                                               (⟨1, 0, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q218 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q216 q217
                                                             have q220 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q102 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|)
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q221 := Tropic.X.NF.add q11 q2 q3 q6 q102 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|) (nat_lit 1)
                                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q102 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 1⟩)
                                                               (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))) rfl q103 q133 q220
                                                             have q222 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|)
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q223 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q192 q222
                                                             have q224 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q223 q220
                                                             have q225 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q6 q7) q221 (Tropic.X.NF.atom q11 q7) q224
                                                             have q227 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q192 q139 q147
                                                             have q228 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q104 q227 q147
                                                             have q230 := Tropic.X.D.good _ true q14 false _ _ q125 (Tropic.Op.maxY q11 b q106)
                                                             have q231 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) b
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) g.val
                                                               (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) x (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))))
                                                             have q232 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q7
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (|b|)
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q233 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q153 q232
                                                             have q234 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 3⟩)
                                                               (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) b (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩)
                                                               (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) g.val (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) x (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                               (Tropic.X.NF.setup q11)))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                               (Tropic.X.NF.setup q11) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 3⟩) (@Cash.Proof.pre (Hy ℝ)
                                                               (Tropic.X.NF.setup q11) (|b|) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))))
                                                             have q235 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q231 q233 q234
                                                             have q237 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q159 q104 q147
                                                             have q238 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q7
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q239 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q161 q238
                                                             have q240 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q7
                                                               (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
                                                             have q241 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q237 q239 q240
                                                             have q242 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
                                                               (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q246 := fun (q1 : ¬Grow (Scale.R.val (peak G)) q8 1) => have q191 := (fun (q15 : Tropic.Cmp q11 q12 q8 q16) => have q145 := (Tropic.Step.cmp_link _ _ _ _ q15
                                                               (Tropic.Step.cmp_z q11 q24 q8 q22 q1) :); have q146 := (Tropic.Step.of_zero _ (Tropic.Op.sub q11 q5 q4) true (Tropic.Op.maxComp q11 q13 q4 q145) :);
                                                               have q151 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q144 q146) q150 :); have q158 := (Tropic.X.D.plus _ _ _ _ _ _
                                                               (Tropic.X.D.scale _ _ _ _ _ _ _ _ q126 q129) q151 q157 :); have q171 := (fun (q98 : ¬Tropic.Promo q11 true q16 q2) => have q105 := (Tropic.X.D.negate _ _ _ _ _
                                                               (Tropic.X.D.lack q11 q16 true q2 q102 q103 q98) q104 :); have q121 := (Tropic.X.D.plus _ _ _ _ _ _ q105 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q111 q117) q120 :);
                                                               have q168 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q121 q158 q165) q166 q167 :); have q169 := (Tropic.Step.sign_zero _ q16
                                                               (Tropic.Op.maxX q11 q13 q4) q168 :); (Tropic.Step.cmp_link _ _ _ _ q15 (Tropic.Step.cmp_z q11 q24 q8 q22 q1) q169 :) :); have q172 := (Tropic.Step.promo_cmp _ _ _ _
                                                               (Classical.byContradiction q171) :); have q176 := (Tropic.Mag.ofMul _ _ _ _ q173 _ _ q174 _ _ q175 (@Eq.refl (Hy ℝ) q2) (Tropic.Step.cmp_link _ q12 _ _ q172 q145) :);
                                                               have q179 := (fun (q177 : Tropic.Good q11 false false x) => Tropic.Step.cmp_link _ q12 _ _ q172 q145 (Tropic.Step.prod_right q11 g.val x q2 rfl q177) :);
                                                               have q181 := (Tropic.Mag.weak _ _ _ _ _ _ q174 _ _ q29 m q179 q180 :); have q182 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q90 _ q176) _ q181 :);
                                                               have q183 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ q90 _ q30) _ q182 :); have q186 := (fun (q184 : Tropic.Good q11 false false g.val) =>
                                                               Tropic.Step.cmp_link _ q12 _ _ q172 q145 (Tropic.Step.prod_left q11 g.val x q2 rfl q184) :); have q187 := (Tropic.Mag.weak _ _ _ _ _ _ q173 _ _ q29 (And.right
                                                               (cost g)) q186 q95 :); have q188 := (Tropic.Mag.plus _ _ _ _ q187 _ (@Tropic.Mag.plus q11 _ q90 _ (@Tropic.Mag.weak q11 _ q90 q12 q8 _
                                                               (@Tropic.spot_intro q11 _ 6 q8 15 rfl rfl) q16 _ (@Tropic.spot_intro q11 _ 10 q16 15 rfl rfl) q15 (Tropic.Step.cmp_z q11 q24 q8 q22 q1) q91) _
                                                               (@Tropic.Mag.weak q11 _ q90 q12 q16 _ (@Tropic.spot_intro q11 _ 10 q16 15 rfl rfl) q2 _ q175 q172 q145 q91)) :); have q189 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _
                                                               (@Tropic.spot_intro q11 _ 6 q8 15 rfl rfl) q1 q23 _ (Tropic.Mag.plus _ _ _ _ q183 _ q188) (@Tropic.checked q11 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _
                                                               (Tropic.Mag.joinOut _ _ _ _ q97 q189) :) :); have q198 := (fun (q9 : ¬Tropic.Cmp q11 q12 q8 q14) => have q194 := (Tropic.X.D.negate _ _ _ _ _
                                                               (Tropic.X.D.small _ false _ true _ _ q193 q9) q192 :); have q196 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q166 q191) q194 q195 :);
                                                               have q197 := (Tropic.X.D.donePos _ _ _ _ q196 (@Tropic.X.NF.add q11 q5 q7 q8 _ _ _ rfl (Tropic.X.NF.atom q11 q5) (Tropic.X.NF.atom q11 q7) q195) :);
                                                               (Tropic.Step.cmp_z q11 q24 q8 q22 q1 q197 :) :); have q202 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q198) (Tropic.Step.cmp_z q11 q24 q8 q22 q1) :);
                                                               have q214 := (fun (q199 : Tropic.Promo q11 false q14 q2) => have q200 := (Tropic.Mag.ofUnit _ _ q90 _ (@Tropic.Mag.ofMul q11 _ _ _ q173 x _ q174 q2 _ q175 (@Eq.refl (Hy ℝ) q2)
                                                               (@Tropic.Step.cmp_link q11 q12 q14 q2 (@Tropic.Step.promo_cmp q11 q14 q2 _ q199) (@Tropic.Step.cmp_link q11 q12 q8 q14 (Classical.byContradiction q198)
                                                               (Tropic.Step.cmp_z q11 q24 q8 q22 q1)))) :); have q204 := (fun (q201 : Tropic.Good q11 false false x) => Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q199) q202
                                                               (Tropic.Step.prod_right q11 g.val x q2 rfl q201) :); have q205 := (Tropic.Mag.weak _ _ _ _ _ _ q174 _ _ q29 m q204 q180 :); have q206 := (Tropic.Mag.plus _ _ _ _
                                                               (@Tropic.Mag.ofUnit q11 _ q90 _ q30) _ (Tropic.Mag.plus _ _ _ _ q200 _ q205) :); have q209 := (fun (q207 : Tropic.Good q11 false false g.val) => Tropic.Step.cmp_link _ q12 _ _
                                                               (Tropic.Step.promo_cmp _ _ _ _ q199) q202 (Tropic.Step.prod_left q11 g.val x q2 rfl q207) :); have q210 := (Tropic.Mag.weak _ _ _ _ _ _ q173 _ _ q29 (And.right
                                                               (cost g)) q209 q95 :); have q211 := (Tropic.Mag.plus _ _ _ _ q210 _ (@Tropic.Mag.plus q11 _ q90 _ (@Tropic.Mag.weak q11 _ q90 q12 q8 _
                                                               (@Tropic.spot_intro q11 _ 6 q8 15 rfl rfl) q14 _ (@Tropic.spot_intro q11 _ 13 q14 15 rfl rfl) (Classical.byContradiction q198) (Tropic.Step.cmp_z q11 q24 q8 q22 q1) q91) _
                                                               (@Tropic.Mag.weak q11 _ q90 q12 q14 _ (@Tropic.spot_intro q11 _ 13 q14 15 rfl rfl) q2 _ q175 (Tropic.Step.promo_cmp _ _ _ _ q199) q202 q91)) :);
                                                               have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q11 _ 6 q8 15 rfl rfl) q1 q23 _ (Tropic.Mag.plus _ _ _ _ q206 _ q211)
                                                               (@Tropic.checked q11 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q97 q212) :) :); have q219 := (Tropic.X.D.plus _ _ _ _ _ _
                                                               (Tropic.X.D.lack q11 q14 false q2 q102 q103 q214) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q215 q117) q218 :); have q226 := (Tropic.Step.of_zero _ (Tropic.Op.sub q11 q6 q7) true
                                                               (Tropic.Op.minComp _ _ _ q202) :); have q229 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q225 q226) q228 :); have q236 := (Tropic.X.D.plus _ _ _ _ _ _
                                                               (Tropic.X.D.scale _ _ _ _ _ _ _ _ q230 q129) q229 q235 :); have q243 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q219 q236 q241) q193 q242 :);
                                                               have q244 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.minX q11 q13 q6) q243 :);
                                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q198) (Tropic.Step.cmp_z q11 q24 q8 q22 q1) q244 :)
                                                             exact Classical.byContradiction q246))

private def centered (G : Scale) [Deep G] (g : Gain) (b : Fuel) : Curve G where
  run x := g.val*x - b.val
  mono := by intro x y h; dsimp; gcongr; exact g.nn
  mod := by intros; (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2 qi3
                     let q2 := g.val * qi2
                     let q3 := q2 - b.val
                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                     let q7 := Q 503000000
                     let q8 := Tropic.Step.zero q6
                     have q10 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q8 q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q7 true q4)
                     let q11 := Tropic.Step.one q6
                     have q12 := Tropic.Step.cmp_link q6 (Scale.v accuracy) q7 q11 (@And.right _ _ (@QS_cmp _)) q10
                     have q13 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                     have q14 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509000000) (Q 510000000) q11) (@Iff.refl _) (Q_gap q13)
                     let q15 := Tropic.Step.cost q6 (Scale.v accuracy)
                     let q16 := Tropic.Step.cost q6 (Scale.v polish)
                     have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q18 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q15) fun h => q11) (Tropic.fork q6 2 (fun h => Scale.v accuracy) fun h =>
                                                        Q 510000000)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => b.val) (Tropic.fork q6 6 (fun h => Q 509000000) fun h => Tropic.Step.cost q6 (Q 509000000))))
                                                        (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q2) fun h => q16) (Tropic.fork q6 10 (fun h => g.val) fun h => qi2)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h =>
                       Scale.v polish) fun h => 2) (Tropic.fork q6 14 (fun h => Tropic.Op.sub q6 2 (Scale.v polish)) fun h => Tropic.Op.sub q6 2 (Scale.v accuracy)))) }
                     have q19 := Tropic.spot_intro q6 q18 3 (Q 510000000) 13 rfl rfl
                     let q20 := Tropic.Mag.join q6 (Q 509000000) (Scale.v G)
                     have q21 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 q20 q7)
                     have q22 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)
                     have q23 := Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) q22
                     have q24 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) 13 rfl rfl
                     have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) _ _ q19 q14 q12 _ q23 q24
                     have q28 := fun (q26 : Tropic.Good q6 false false b.val) => @Iff.mp (0 < b.val) (¬Tropic.Good q6 true true b.val) (Tropic.Op.ltNot q6 q8 b.val) (@And.left _ _ (@fuel_spec b)) (Tropic.Step.of_zero q6 b.val true q26)
                     have q29 := Tropic.spot_intro q6 q18 2 (Scale.v accuracy) 13 rfl rfl
                     let q31 := Tropic.Step.two q6
                     have q32 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl)
                     have q33 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q32)
                     have q36 := fun (q34 : Tropic.Good q6 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q34)
                     have q41 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q3 _ (Tropic.spot_intro q6 q18 4 q3 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 5 b.val 13 rfl rfl) q2 _
                       (@Tropic.spot_intro q6 q18 8 q2 13 rfl rfl) (@Tropic.Op.subRow q6 q2 _)))
                     have q43 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q20)
                     have q44 := Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) q43
                     have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) _ _ q19 q14 q12 _ q44 q24
                     have q46 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q32)
                     have q57 := Tropic.spot_intro q6 q18 12 (Scale.v polish) 13 rfl rfl
                     have q62 := fun (q60 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q60)
                     have q73 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q6 q18 _ (@Tropic.Lin.rscale q6 q18 _ _ (@Tropic.spot_intro q6 q18 13 _ 13 rfl rfl) q11 _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) 1 2
                       (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 14 _ 13 rfl rfl) _ _ q57 _ _ (@Tropic.spot_intro q6 q18 13 _ 13 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                     have q74 := Tropic.spot_intro q6 q18 14 (Tropic.Op.sub q6 2 (Scale.v polish)) 13 rfl rfl
                     have q75 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v polish))) (Tropic.Op.leSub q6 2 (Scale.v polish)) (Scale.two_le (QS 509000000))
                     have q78 := fun (q72 : ¬Tropic.Promo q6 true q11 (Scale.v polish)) => have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q57 q72)
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 14))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q74 q75) :);
                       (Tropic.Lin.finish q6 q18 true q11 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                          (Nat.pow 13 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 14)) (Tropic.Pack.spot (Nat.pow 13 12)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 14)))))
                          (Tropic.Lin.plus _ _ _ _ _ q73 _ q76) 1 (@Tropic.checked q6 q18 _ 13 rfl rfl) (Tropic.Step.pos_one q6) :)
                     have q79 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q78)
                     have q80 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q20)
                     have q81 := Tropic.Mag.weak _ _ _ _ _ _ q57 _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q31 _ _ q79 q12) q80
                     have q98 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q20 q7)
                     have q101 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q6 q18 _ (@Tropic.Lin.rscale q6 q18 _ _ (@Tropic.spot_intro q6 q18 13 _ 13 rfl rfl) q11 _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) 1 2
                       (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 15 _ 13 rfl rfl) _ _ q29 _ _ (@Tropic.spot_intro q6 q18 13 _ 13 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                     have q102 := Tropic.spot_intro q6 q18 15 (Tropic.Op.sub q6 2 (Scale.v accuracy)) 13 rfl rfl
                     have q103 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v accuracy))) (Tropic.Op.leSub q6 2 (Scale.v accuracy)) (Scale.two_le (QS 503000000))
                     have q106 := fun (q100 : ¬Tropic.Promo q6 true q11 (Scale.v accuracy)) => have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q29 q100)
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q102 q103) :);
                       (Tropic.Lin.finish q6 q18 true q11 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                          (Nat.pow 13 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 2)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15)))))
                          (Tropic.Lin.plus _ _ _ _ _ q101 _ q104) 1 (@Tropic.checked q6 q18 _ 13 rfl rfl) (Tropic.Step.pos_one q6) :)
                     have q107 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q106)
                     have q108 := Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q31 _ _ q107 q12) (@Tropic.Mag.rightMark q6 _ q20 q7 q21)
                     have q114 := Tropic.spot_intro q6 q18 6 (Q 509000000) 13 rfl rfl
                     have q115 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509000000 rfl
                     have q116 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Q 509000000) q11) (@Iff.refl _) (Q_gap q115)
                     have q117 := Tropic.Mag.weak _ _ _ q31 _ _ q114 _ _ (@Tropic.spot_intro q6 q18 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 (Q 509000000)) (Tropic.Step.cmp_z _ _ _ _ q116) q98
                     have q118 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q18 _ _ _ (@Tropic.spot_intro q6 q18 7 _ 13 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21))) _ q117
                     have q119 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q18 _ _ q32) _ q118
                     have q120 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) 13 rfl rfl
                     have q121 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) _ _ q114 q116 q12 _ q119 q120
                     have q123 := fun (q1 : ¬Scale.Mod G q3) => have q89 := (fun (q42 : Tropic.Cmp q6 q31 q3 q2) => have q47 := (Tropic.Step.cmp_link _ _ _ _ q42 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q11 q1) :);
                       have q48 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q18 10 g.val 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 11 qi2 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 8 q2 13 rfl rfl) rfl q47 :);
                       have q49 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.ofUnit _ _ q20 _ q48) :); have q52 := (fun (q50 : Tropic.Good q6 false false qi2) => Tropic.Step.cmp_link _ _ _ _ q42 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q11 q1)
                       (Tropic.Step.prod_right q6 g.val qi2 q2 rfl q50) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 11 qi2 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) qi3 q52 q43 :);
                       have q56 := (fun (q54 : Tropic.Good q6 false false g.val) => Tropic.Step.cmp_link _ _ _ _ q42 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q11 q1) (Tropic.Step.prod_left q6 g.val qi2 q2 rfl q54) :);
                       have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 11 qi2 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) qi3 q52 (Tropic.Mag.rootMark q6 (Scale.v G)) :);
                       have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 4 q3 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 8 q2 13 rfl rfl) q42 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q11 q1) (Tropic.Mag.twoMark q6
                       (Scale.v G)) :); have q70 := (fun (q58 : Tropic.Cmp q6 q31 q16 q11) => have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 9 q16 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) q58 q62
                       (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q64 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 9 q16 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q33 _ q63) (@Tropic.checked q6 q18 _ 13 rfl rfl) :);
                       have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 10 g.val 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) (And.right (cost g)) q56 q64 :); have q67 := (Tropic.Mag.plus _ _ _ _ q59 _
                       (Tropic.Mag.plus _ _ _ _ q65 _ q66) :); have q68 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q18 _ _ q33 _ (@Tropic.Mag.ofUnit q6 q18 _ _ q48)) _ q67 :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q3 13 rfl rfl) q1 q12 _ q68 (@Tropic.checked q6 q18 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :);
                       have q71 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q6 q18 9 q16 13 rfl rfl) _ _ q57 (Tropic.Step.cost_ub _ _ q70) q62 (Tropic.Mag.twoMark q6 q20) :); have q82 := (Tropic.Mag.plus _ _ _ _ q46 _
                       (Tropic.Mag.plus _ _ _ _ q71 _ q81) :); have q83 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 9 q16 13 rfl rfl) _ q82 (@Tropic.checked q6 q18 _ 13 rfl rfl) :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _
                       (Tropic.spot_intro q6 q18 10 g.val 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) (And.right (cost g)) q56 q83 :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 4 q3 13 rfl rfl) _ _
                       (Tropic.spot_intro q6 q18 8 q2 13 rfl rfl) q42 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q11 q1) (Tropic.Mag.twoMark q6 q20) :); have q86 := (Tropic.Mag.plus _ _ _ _ q53 _ (Tropic.Mag.plus _ _ _ _ q84 _ q85) :);
                       have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q3 13 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q49 _ q86)
                       (@Tropic.checked q6 q18 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q45 q87) :) :); have q90 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q18 8 q2 13 rfl rfl) q89 :);
                       have q94 := (fun (q40 : ¬Tropic.Cmp q6 q31 q3 b.val) => have q91 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q18 5 b.val 13 rfl rfl) q40 :); have q92 := (Tropic.Lin.plus _ _ _ _
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) q90 (Tropic.Pack.spot (Nat.pow 13 5)) q91 :); (Tropic.Lin.finish q6 q18 false q3 true (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q6 q18 4 q3 13 rfl rfl)
                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Pack.plus
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q92) 0 (@Tropic.checked q6 q18 _ 13 rfl rfl) (Tropic.Step.cmp_z q6
                       (Scale.v G) q3 q11 q1) :) :); have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 4 q3 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 5 b.val 13 rfl rfl) (Classical.byContradiction q94) (Tropic.Step.cmp_z q6
                       (Scale.v G) q3 q11 q1) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q97 := (fun (q30 : Tropic.Cmp q6 q31 q15 q11) => have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q15 13 rfl rfl) _ _
                       (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) q30 q36 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q38 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q15 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q33 _ q37)
                       (@Tropic.checked q6 q18 _ 13 rfl rfl) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 b.val 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) (And.left (@And.right _ _
                       (@fuel_spec b))) q28 q38 :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q3 13 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q39 _ q95)
                       (@Tropic.checked q6 q18 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :); have q99 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q6 q18 0 q15 13 rfl rfl) _ _ q29 (Tropic.Step.cost_ub _ _ q97) q36 q98 :);
                       have q109 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q18 _ _ (@Tropic.Mag.negUnit q6 q18 _ (@Tropic.Mag.ofOne q6 q18 _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q99 _ q108) :);
                       have q110 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q15 13 rfl rfl) _ q109 (@Tropic.checked q6 q18 _ 13 rfl rfl) :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _
                       (Tropic.spot_intro q6 q18 5 b.val 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) (And.left (@And.right _ _ (@fuel_spec b))) q28 q110 :); have q112 := (Tropic.Mag.plus _ _ _ _ q111 _
                       (@Tropic.Mag.weak q6 q18 _ q31 q3 _ (Tropic.spot_intro q6 q18 4 q3 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 5 b.val 13 rfl rfl) (Classical.byContradiction q94) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q11 q1) q98) :);
                       have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q3 13 rfl rfl) q1 q12 _ q112 (@Tropic.checked q6 q18 _ 13 rfl rfl) :);
                       have q122 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q113) q121 :); (Tropic.Mag.finish _ _ q122 :)
                     exact Classical.byContradiction q123)
  legal := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty g.val) J) ‹Plot x›))) (legal_auto b.val J))

private theorem centered_energy (X : E.Ray) (g : Gain) (b : Fuel) :
    (g.on X).d2 (b.constant E) = (X.bend (centered G g b)).energy := by
  unfold Fuel.constant; (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.d (Obj.Flag.rescore (X.val w) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal) (Obj.const (E.V w) b.val
                           (Fuel.constant._proof_1 b)) ^ 2 = Obj.Flag.pair (Obj.Flag.rescore (X.val w) (centered G g b).run (centered G g b).mono (centered G g b).mod (centered G g b).legal) (Obj.Flag.rescore (X.val w) (centered G g b).run
                           (centered G g b).mono (centered G g b).mod (centered G g b).legal) from (by
                            rename_i qi1
                            set_option backward.isDefEq.respectTransparency false in
                            have q1 := @Fuel.constant._proof_1 _ qi1 b
                            have q2 := @Ray.stat_energy G κ C E (Ray.bend X (centered G g b))
                            have q3 := @id (∀ (w : NSA.Obj.El E.Ω), Obj.Flag.d ((on g X).val w) ((const E b.val q1).val w) ^ 2 = Obj.Flag.pair ((Ray.bend X (centered G g b)).val w) ((Ray.bend X (centered G g b)).val w) :) q0
                            exact Stat.same (@Ray.stat_d2 G κ C E (on g X) (const E b.val q1)) q2 q3)); intro w; 
                                          (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → ((curve g G).run x - b.val) ^ 2 = (centered G g b).run x * (centered G g b).run x from (by
                                              rename_i qi1
                                              set_option backward.isDefEq.respectTransparency false in
                                              let q1 := X.val w
                                              have q2 := @Obj.Stage.Eval.x G κ C (E.V w) q1 q1 (Obj.stageOf q1 q1)
                                              have q3 := Obj.Stage.Eval.rescore q2 _ (@Curve.mono G (curve g G)) (@Curve.mod G (curve g G)) (@Curve.legal G (curve g G))
                                              have q4 := @Obj.Stage.Eval.const _ κ C (E.V w) q1 q1 (Obj.stageOf q1 q1) _ (@Fuel.constant._proof_1 _ qi1 b)
                                              have q5 := Obj.Stage.Eval.rescore q2 _ (@Curve.mono G (centered G g b)) (@Curve.mod G (centered G g b)) (@Curve.legal G (centered G g b))
                                              have q6 := Obj.Stage.eq (Obj.Stage.Eval.d q3 q4) (Obj.Stage.Eval.pair q5 q5)
                                              exact Obj.Stage.finish _ q6 q0)); intros
  dsimp [Gain.curve,centered]; ring

theorem center (k : d.Expense e L) (g : Gain) (t) (b : Fuel) :
    ((g.on (e.tok t)).d2 (b.constant D)).val ≤ₐ[polish.v]
      L * ((g.on (d.tok t)).d2 (b.constant E)).val := by
  rw [centered_energy,centered_energy]
  exact k.energy _ rfl (by intro x m; dsimp [centered]; (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1 _
                                                         let q2 := g.val * x
                                                         let q3 := q2 - b.val
                                                         let q4 := Scale.v polish
                                                         have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                         let q8 := Tropic.Step.one q7
                                                         let q10 := Q 503000000
                                                         let q11 := Tropic.Step.zero q7
                                                         have q13 := fun (q9 : Tropic.Good q7 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q7 true true q10) (Tropic.Op.ltNot q7 q11 q10) (@And.left _ _ (@Q_large _))
                                                           (Tropic.Step.of_zero q7 q10 true q9)
                                                         have q14 := Tropic.Step.cmp_link q7 (Scale.v accuracy) q10 q8 (@And.right _ _ (@QS_cmp _)) q13
                                                         have q15 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                         have q16 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509000000) (Q 510000000) q8) (@Iff.refl _) (Q_gap q15)
                                                         let q17 := Scale.R.val (Scale.res G q4)
                                                         let q18 := q4 - q17
                                                         let q19 := Tropic.Step.cost q7 q4
                                                         have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         let q21 := Tropic.Step.cost q7 (Scale.v accuracy)
                                                         let q22 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q18) fun h => q8) (Tropic.fork q7 2 (fun h => q19)
                                                                                            fun h => q4)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Q 510000000) fun h => Q 509000000) (Tropic.fork q7 6 (fun h => 2) (Tropic.fork q7 7
                                                                                            (fun h => Tropic.Op.sub q7 2 q4) fun h => q17)))) (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q3) fun h => g.val)
                                                           (Tropic.fork q7 11 (fun h => x) (Tropic.fork q7 12 (fun h => q2) fun h => Tropic.Step.cost q7 q17))) (Tropic.fork q7 15 (Tropic.fork q7 14 (fun h => b.val) fun h => q21)
                                                           (Tropic.fork q7 16 (fun h => Scale.v accuracy) (Tropic.fork q7 17 (fun h => q10) fun h => Tropic.Op.sub q7 2 (Scale.v accuracy))))) }
                                                         have q23 := Tropic.spot_intro q7 q22 4 (Q 510000000) 13 rfl rfl
                                                         have q24 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G))
                                                         have q25 := Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.rightMark _ _ _ _ q24)
                                                         have q26 := Tropic.checked q7 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) 13 rfl rfl
                                                         have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) _ _ q23 q16 q14 _ q25 q26
                                                         let q29 := Tropic.Step.two q7
                                                         have q30 := Tropic.spot_intro q7 q22 5 (Q 509000000) 13 rfl rfl
                                                         have q31 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509000000 rfl
                                                         have q32 := @Iff.mp _ (¬Tropic.Cmp q7 q10 (Q 509000000) q8) (@Iff.refl _) (Q_gap q31)
                                                         have q33 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl)
                                                         have q34 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q33)
                                                         have q37 := fun (q35 : Tropic.Good q7 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q35)
                                                         have q41 := Tropic.checked q7 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) 13 rfl rfl
                                                         have q43 := fun (q28 : Tropic.Cmp q7 q29 q19 q8) => have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 2 q19 13 rfl rfl) _ _
                                                           (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) q28 q37 (Tropic.Mag.twoMark q7 q10) :); have q39 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q22 2 q19 13 rfl rfl) _
                                                           (Tropic.Mag.plus _ _ _ _ q34 _ q38) (@Tropic.checked q7 q22 _ 13 rfl rfl) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl)
                                                           (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q32) q39 :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) _ _ q30 q32 q14 _ q40 q41 :); (Tropic.Mag.finish _ _ q42 :)
                                                         have q44 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G))
                                                         have q45 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q7 q22 2 q19 13 rfl rfl) _ _ (Tropic.spot_intro q7 q22 3 q4 13 rfl rfl) (Tropic.Step.cost_ub _ _ q43) q37 q44
                                                         have q47 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q22 _ (@Tropic.Lin.rscale q7 q22 _ _ (@Tropic.spot_intro q7 q22 6 _ 13 rfl rfl) q8 _
                                                           (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _ (@Tropic.Lin.radd q7 q22 _ _ (@Tropic.spot_intro q7 q22 7 _ 13 rfl rfl) q4 _
                                                           (Tropic.spot_intro q7 q22 3 q4 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q22 6 _ 13 rfl rfl) (@Tropic.Op.subRow q7 _ q4)))
                                                         have q49 := Tropic.spot_intro q7 q22 7 (Tropic.Op.sub q7 2 q4) 13 rfl rfl
                                                         have q50 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 q4)) (Tropic.Op.leSub q7 2 q4) (Scale.two_le (QS 509000000))
                                                         have q53 := fun (q46 : ¬Tropic.Promo q7 true q8 q4) => have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q22 3 q4 13 rfl rfl) q46 :);
                                                           have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))
                                                           (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q49 q50) :); (Tropic.Lin.finish q7 q22 true q8 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                             (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot
                                                                                                             (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q51) 1
                                                                                                             (@Tropic.checked q7 q22 _ 13 rfl rfl) (Tropic.Step.pos_one q7) :)
                                                         have q54 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53)
                                                         have q55 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 3 q4 13 rfl rfl) _ _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) (@And.left _ _ (@QS_cmp _))
                                                           (Tropic.Step.cmp_link _ q29 _ _ q54 q14) (@Tropic.Mag.leftMark q7 _ _ _ q24)
                                                         have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q22 _ _ (@Tropic.Mag.negUnit q7 q22 _ (@Tropic.Mag.ofOne q7 q22 _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl)))) _
                                                           (Tropic.Mag.plus _ _ _ _ q45 _ q55)
                                                         have q57 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q22 2 q19 13 rfl rfl) _ q56 (@Tropic.checked q7 q22 _ 13 rfl rfl)
                                                         have q58 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q7 q22 2 q19 13 rfl rfl) q57
                                                         have q59 := Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.weak q7 q22 _ q29 q4 _ (Tropic.spot_intro q7 q22 3 q4 13 rfl rfl) q19 _ (Tropic.spot_intro q7 q22 2 q19 13 rfl rfl)
                                                           (@Tropic.Step.cost_lb q7 q4) (Tropic.Step.cmp_link _ q29 _ _ q54 q14) q44)
                                                         have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q22 _ _ (@Tropic.Mag.ofOne q7 q22 _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl))) _ q59
                                                         have q63 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q4 q8) => have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) _ _
                                                           (Tropic.spot_intro q7 q22 3 q4 13 rfl rfl) q5 q14 _ q60 (@Tropic.checked q7 q22 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q61) :)
                                                         have q64 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q63)
                                                         have q65 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q18) (@Iff.refl _) q64
                                                         have q75 := fun (q73 : Tropic.Good q7 false false b.val) => @Iff.mp (0 < b.val) (¬Tropic.Good q7 true true b.val) (Tropic.Op.ltNot q7 q11 b.val) (@And.left _ _ (@fuel_spec b))
                                                           (Tropic.Step.of_zero q7 b.val true q73)
                                                         have q76 := Tropic.spot_intro q7 q22 16 (Scale.v accuracy) 13 rfl rfl
                                                         have q78 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q33)
                                                         have q81 := fun (q79 : Tropic.Good q7 false false q21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q79)
                                                         have q85 := @Iff.mp _ (¬Tropic.Cmp q7 q29 q10 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                         have q86 := Tropic.checked q7 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 17))))) 13 rfl rfl
                                                         have q88 := fun (q77 : Tropic.Cmp q7 q29 q21 q8) => have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 15 q21 13 rfl rfl) _ _
                                                           (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) q77 q81 (Tropic.Mag.rootMark q7 q29) :); have q83 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q22 15 q21 13 rfl rfl) _
                                                           (Tropic.Mag.plus _ _ _ _ q78 _ q82) (@Tropic.checked q7 q22 _ 13 rfl rfl) :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 17 q10 13 rfl rfl) _ _
                                                           (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) (@And.right _ _ (@QS_cmp _)) q13 q83 :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) _ _
                                                           (Tropic.spot_intro q7 q22 17 q10 13 rfl rfl) q85 q14 _ q84 q86 :); (Tropic.Mag.finish _ _ q87 :)
                                                         have q89 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q10 q17)
                                                         have q90 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q7 q22 15 q21 13 rfl rfl) _ _ q76 (Tropic.Step.cost_ub _ _ q88) q81 q89
                                                         have q92 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q22 _ (@Tropic.Lin.rscale q7 q22 _ _ (@Tropic.spot_intro q7 q22 6 _ 13 rfl rfl) q8 _
                                                           (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _ (@Tropic.Lin.radd q7 q22 _ _ (@Tropic.spot_intro q7 q22 18 _ 13 rfl rfl) _ _ q76 _ _
                                                           (@Tropic.spot_intro q7 q22 6 _ 13 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
                                                         have q93 := Tropic.spot_intro q7 q22 18 (Tropic.Op.sub q7 2 (Scale.v accuracy)) 13 rfl rfl
                                                         have q94 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 (Scale.v accuracy))) (Tropic.Op.leSub q7 2 (Scale.v accuracy)) (Scale.two_le (QS 503000000))
                                                         have q97 := fun (q91 : ¬Tropic.Promo q7 true q8 (Scale.v accuracy)) => have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 16)))
                                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q76 q91) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 18))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q93 q94) :);
                                                           (Tropic.Lin.finish q7 q22 true q8 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 13 18)) (Tropic.Pack.spot (Nat.pow 13 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 13 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 18))))) (Tropic.Lin.plus _ _ _ _ _ q92 _ q95) 1 (@Tropic.checked q7 q22 _ 13 rfl rfl)
                                                              (Tropic.Step.pos_one q7) :)
                                                         have q98 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q97)
                                                         have q99 := Tropic.Mag.weak _ _ _ _ _ _ q76 _ _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q29 _ _ q98 q14)
                                                           (@Tropic.Mag.leftMark q7 _ q10 q17 (@Tropic.Mag.rootMark q7 _))
                                                         have q100 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q22 _ _ (Tropic.Mag.negUnit _ _ _ q33)) _ (Tropic.Mag.plus _ _ _ _ q90 _ q99)
                                                         have q101 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q22 15 q21 13 rfl rfl) _ q100 (@Tropic.checked q7 q22 _ 13 rfl rfl)
                                                         have q102 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 14 b.val 13 rfl rfl) _ _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) (And.left (@And.right _ _
                                                           (@fuel_spec b))) q75 q101
                                                         have q104 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q7 q22 _ (@Tropic.Lin.radd q7 q22 q3 _ (Tropic.spot_intro q7 q22 9 q3 13 rfl rfl) _ _
                                                           (Tropic.spot_intro q7 q22 14 b.val 13 rfl rfl) q2 _ (@Tropic.spot_intro q7 q22 12 q2 13 rfl rfl) (@Tropic.Op.subRow q7 q2 _)))
                                                         have q106 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q33)
                                                         have q147 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q53)
                                                         have q152 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q33)
                                                         have q153 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q7 q22 2 q19 13 rfl rfl)
                                                         have q156 := fun (q1 : ¬Grow (Scale.R.val (peak G)) q3 1) => have q142 := (fun (q67 : Tropic.Cmp q7 q29 q4 q17) => have q68 := (Tropic.Mag.plus _ _ _ _
                                                           (@Tropic.Mag.marked q7 q22 _ q17 _ (@Tropic.spot_intro q7 q22 13 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 _ q10 q17 (@Tropic.Mag.rootMark q7 _))) _
                                                           (@Tropic.Mag.weak q7 q22 _ q29 q17 _ (Tropic.spot_intro q7 q22 8 q17 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q22 13 _ 13 rfl rfl) (@Tropic.Step.cost_lb q7 q17)
                                                           (@Tropic.Step.cmp_link q7 q29 q4 q17 q67 (Tropic.Step.cmp_link _ q29 _ _ q54 q14)) (@Tropic.Mag.twoMark q7 _)) :); have q69 := (Tropic.Mag.plus _ _ _ _ q68 _
                                                           (@Tropic.Mag.plus q7 q22 _ _ (@Tropic.Mag.weak q7 q22 _ q29 q19 _ (Tropic.spot_intro q7 q22 2 q19 13 rfl rfl) q4 _ (Tropic.spot_intro q7 q22 3 q4 13 rfl rfl)
                                                           (Tropic.Step.cost_ub _ _ q43) q37 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q22 _ q29 q4 _ (Tropic.spot_intro q7 q22 3 q4 13 rfl rfl) q17 _
                                                           (Tropic.spot_intro q7 q22 8 q17 13 rfl rfl) q67 (Tropic.Step.cmp_link _ q29 _ _ q54 q14) (@Tropic.Mag.twoMark q7 _))) :); have q70 := (Tropic.Mag.forceMark _ _ _ _ _
                                                           (Tropic.spot_intro q7 q22 2 q19 13 rfl rfl) _ q69 (@Tropic.checked q7 q22 _ 13 rfl rfl) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _
                                                           (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q32) q70 :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) _ _ q30 q32 q14 _ q71 q41 :); have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 3 q4 13 rfl rfl) _ _
                                                           (Tropic.spot_intro q7 q22 8 q17 13 rfl rfl) q67 (Tropic.Step.cmp_link _ q29 _ _ q54 q14) (Tropic.Mag.twoMark q7 q17) :); have q133 := (fun (q105 : Tropic.Cmp q7 q29 q3 q2) =>
                                                           have q107 := (Tropic.Step.cmp_link _ _ _ _ q105 (Tropic.Step.cmp_z q7 q17 q3 q8 q1) :); have q108 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q22 10 g.val 13 rfl rfl) _ _
                                                           (Tropic.spot_intro q7 q22 11 x 13 rfl rfl) _ _ (Tropic.spot_intro q7 q22 12 q2 13 rfl rfl) rfl q107 :); have q109 := (Tropic.Mag.ofUnit _ _ q17 _ q108 :); have q112 := (fun
                                                           (q110 : Tropic.Good q7 false false x) => Tropic.Step.cmp_link _ _ _ _ q105 (Tropic.Step.cmp_z q7 q17 q3 q8 q1) (Tropic.Step.prod_right q7 g.val x q2 rfl q110) :);
                                                           have q113 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 11 x 13 rfl rfl) _ _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) m q112 (Tropic.Mag.rootMark q7 q17) :);
                                                           have q116 := (fun (q114 : Tropic.Good q7 false false g.val) => Tropic.Step.cmp_link _ _ _ _ q105 (Tropic.Step.cmp_z q7 q17 q3 q8 q1)
                                                           (Tropic.Step.prod_left q7 g.val x q2 rfl q114) :); have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 9 q3 13 rfl rfl) _ _
                                                           (Tropic.spot_intro q7 q22 12 q2 13 rfl rfl) q105 (Tropic.Step.cmp_z q7 q17 q3 q8 q1) (Tropic.Mag.twoMark q7 q17) :); have q124 := (fun (q117 : Tropic.Cmp q7 q29 q19 q8) =>
                                                           have q118 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q22 2 q19 13 rfl rfl) _ (@Tropic.Mag.plus q7 q22 q17 _ q106 _ (@Tropic.Mag.weak q7 q22 q17 q29 q19 _
                                                           (Tropic.spot_intro q7 q22 2 q19 13 rfl rfl) q8 _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) q117 q37 (@Tropic.Mag.twoMark q7 q17))) (@Tropic.checked q7 q22 _ 13 rfl rfl) :);
                                                           have q119 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 10 g.val 13 rfl rfl) _ _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) (And.right (cost g)) q116 q118 :);
                                                           have q121 := (Tropic.Mag.plus _ _ _ _ q113 _ (Tropic.Mag.plus _ _ _ _ q119 _ q120) :); have q122 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q106 _ q109) _ q121 :);
                                                           have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q22 9 q3 13 rfl rfl) q1 q14 _ q122
                                                           (@Tropic.checked q7 q22 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q123 :) :); have q125 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q7 q22 2 q19 13 rfl rfl) _ _
                                                           (Tropic.spot_intro q7 q22 3 q4 13 rfl rfl) (Tropic.Step.cost_ub _ _ q124) q37 (Tropic.Mag.twoMark q7 q17) :); have q127 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q22 q17 _
                                                           (@Tropic.Mag.marked q7 q22 q17 q17 _ (@Tropic.spot_intro q7 q22 13 _ 13 rfl rfl) (Tropic.Mag.rootMark q7 q17)) _ (@Tropic.Mag.weak q7 q22 q17 q29 q17 _
                                                           (Tropic.spot_intro q7 q22 8 q17 13 rfl rfl) _ _ (@Tropic.spot_intro q7 q22 13 _ 13 rfl rfl) (@Tropic.Step.cost_lb q7 q17) (@Tropic.Step.cmp_link q7 q29 q4 q17 q67
                                                           (Tropic.Step.cmp_link _ q29 _ _ q54 q14)) (@Tropic.Mag.twoMark q7 q17))) _ (Tropic.Mag.plus _ _ _ _ q125 _ q126) :); have q128 := (Tropic.Mag.forceMark _ _ _ _ _
                                                           (Tropic.spot_intro q7 q22 2 q19 13 rfl rfl) _ q127 (@Tropic.checked q7 q22 _ 13 rfl rfl) :); have q129 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q7 q22 10 g.val 13 rfl rfl) _ _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) (And.right (cost g)) q116 q128 :); have q130 := (Tropic.Mag.plus _ _ _ _ q113 _
                                                           (Tropic.Mag.plus _ _ _ _ q129 _ q120) :); have q131 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q106 _ q109) _ q130 :); have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q22 9 q3 13 rfl rfl) q1 q14 _ q131 (@Tropic.checked q7 q22 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q132 :) :);
                                                           have q134 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q22 12 q2 13 rfl rfl) q133 :); have q138 := (fun (q103 : ¬Tropic.Cmp q7 q29 q3 b.val) =>
                                                           have q135 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q22 14 b.val 13 rfl rfl) q103 :); have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 13 12))) q134 (Tropic.Pack.spot (Nat.pow 13 14)) q135 :); (Tropic.Lin.finish q7 q22 false q3 true (Tropic.Pack.spot (Nat.pow 13 9))
                                                           (Tropic.spot_intro q7 q22 9 q3 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot
                                                           (Nat.pow 13 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))) (Tropic.Pack.spot
                                                           (Nat.pow 13 14)))) (Tropic.Lin.plus _ _ _ _ _ q104 _ q136) 0 (@Tropic.checked q7 q22 _ 13 rfl rfl) (Tropic.Step.cmp_z q7 q17 q3 q8 q1) :) :);
                                                           have q139 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 9 q3 13 rfl rfl) _ _ (Tropic.spot_intro q7 q22 14 b.val 13 rfl rfl) (Classical.byContradiction q138)
                                                           (Tropic.Step.cmp_z q7 q17 q3 q8 q1) q89 :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q22 1 q8 13 rfl rfl) _ _
                                                           (Tropic.spot_intro q7 q22 9 q3 13 rfl rfl) q1 q14 _ (Tropic.Mag.plus _ _ _ _ q102 _ q139) (@Tropic.checked q7 q22 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _
                                                           (Tropic.Mag.joinOut _ _ _ _ q72 q140) :) :); have q143 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q22 8 q17 13 rfl rfl) q142 :); have q149 := (fun
                                                           (q66 : ¬Tropic.Promo q7 true q4 q18) => have q144 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q22 0 q18 13 rfl rfl) q66 :); have q145 := (Tropic.Lin.plus _ _ _ _
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) q143 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q144 :); have q146 := (Tropic.Lin.plus _ _ _ _ _
                                                           (@Tropic.Lin.ofZero q7 q22 _ q4 _ (@Tropic.Lin.radd q7 q22 q18 _ (@Tropic.spot_intro q7 q22 0 q18 13 rfl rfl) q17 _ (@Tropic.spot_intro q7 q22 8 q17 13 rfl rfl) q4 _
                                                           (Tropic.spot_intro q7 q22 3 q4 13 rfl rfl) (@Tropic.Op.subRow q7 q4 q17))) _ q145 :); (Tropic.Lin.finish q7 q22 true q4 true (Tropic.Pack.spot (Nat.pow 13 3))
                                                           (Tropic.spot_intro q7 q22 3 q4 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 8)))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 13 0))))) q146 0 (@Tropic.checked q7 q22 _ 13 rfl rfl) q147 :) :); have q150 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q149) :);
                                                           have q151 := (Tropic.Step.cmp_link _ q29 _ _ q150 (Tropic.Step.cmp_link _ q29 _ _ q54 q14) :); have q154 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q152 _ q153) _
                                                           (@Tropic.Mag.plus q7 q22 _ _ (@Tropic.Mag.weak q7 q22 _ q29 q19 _ (Tropic.spot_intro q7 q22 2 q19 13 rfl rfl) q4 _ (Tropic.spot_intro q7 q22 3 q4 13 rfl rfl)
                                                           (Tropic.Step.cost_ub _ _ q43) q37 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q22 _ q29 q4 _ (Tropic.spot_intro q7 q22 3 q4 13 rfl rfl) q18 _
                                                           (Tropic.spot_intro q7 q22 0 q18 13 rfl rfl) q150 (Tropic.Step.cmp_link _ q29 _ _ q54 q14) (@Tropic.Mag.twoMark q7 _))) :); have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q65 q151 _ q154 (@Tropic.checked q7 q22 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q155 :)
                                                         exact Classical.byContradiction q156))

end Deck.Expense
end OAI.NumberTheory.RankCircuits.XTR.Player
