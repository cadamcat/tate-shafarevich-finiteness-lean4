-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Coin
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Fold

/-!
# The two fixed graphs for greedy + sparse packing

`rich_exists` and `fan_exists` use elementary probabilistic method:
random iid edge data; union bound over pairs of masks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {I J : Type}

/-- What counts as sparse. -/
def sparse (I : Type) := Nat.card I / 2 ^ 256

def richSize (I : Type) := 2 ^ shield 520 * Nat.card I

/-- No large rectangle avoiding these edges. -/
def Rich (edges : Fin (richSize I) → I × I) : Prop :=
  ∀ a b, sparse I < pop a → sparse I < pop b →
    ∃ e, a (edges e).1 ∧ b (edges e).2

section Rich
variable [Finite I]

open Real

-- for evaluating the literal-richness factor 2^520
set_option exponentiation.threshold 520 in
set_option maxHeartbeats 4000000 in
private lemma prob_bad [Nonempty I] (a b : I → Prop) :
    prob (fun edges : Fin (richSize I) → I × I =>
      sparse I < pop a ∧ sparse I < pop b ∧
      ∀ e, ¬ (a (edges e).1 ∧ b (edges e).2)) ≤ exp (-8 * Nat.card I) := by
  by_cases he : sparse I < pop a ∧ sparse I < pop b
  case neg =>
    rcases not_and_or.mp he with h | h <;>
      (simp only [h, false_and, and_false]
       simpa [prob, pop] using (exp_pos (-8 * (Nat.card I : ℝ))).le)
  simp only [he.1, he.2, true_and]
  rw [prob_const (b := fun p : I × I => ¬ (a p.1 ∧ b p.2)), Nat.card_fin]
  let x := prob (fun p : I × I => a p.1 ∧ b p.2)
  calc
    _ ≤ exp (-x) ^ richSize I := by
      apply pow_le_pow_left₀ (by unfold prob; positivity)
      rw [prob_not]
      change 1 - x ≤ _
      linarith [add_one_le_exp (-x)]
    _ ≤ _ := by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2
       have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
       let q2 : ℝ := Nat.cast (Nat.card I)
       let q3 := -8 * q2
       have q4 := @congrArg _ Prop _ _ (fun _a => _a ≤ rexp q3) (Eq.symm (exp_nat_mul (-x) (richSize I)))
       have q5 := propext (@exp_le_exp (Nat.cast (richSize I) * -x) q3)
       have q6 := @congrArg _ Prop _ _ (fun _a => Nat.cast (2 ^ shield 520 * Nat.card I) * -(Nat.cast _a / Nat.cast (Nat.card (I × I))) ≤ q3 :) (@pop_prod _ _ qi1 qi1 a b)
       let q7 : ℝ := Nat.cast (pop a * pop b)
       have q8 := @congrArg _ Prop _ _ (fun _a => Nat.cast (2 ^ shield 520 * Nat.card I) * -(q7 / Nat.cast _a) ≤ q3 :) (Nat.card_prod I I)
       let q9 : ℝ := Nat.cast (Nat.card I * Nat.card I)
       have q10 := @congrArg _ Prop _ _ (fun _a => Nat.cast (2 ^ _a * Nat.card I) * -(q7 / q9) ≤ q3 :) (shield_eq 520)
       let q12 := q2 * q2
       let q13 := log q12
       let q14 := Money.NormLemma.qp 7 0 * q2
       let q15 := Money.scale 2500 (log q14)
       have q16 := Money.payLeft _ _ _ q15 _ (Money.payLeaf 2500 2500 q13)
       let q17 : ℝ := Nat.cast (pop a)
       let q18 := Money.scale 2500 (log q17)
       let q19 := log q2
       let q20 := Money.scale 7500 q19
       let q21 : ℝ := Nat.cast (pop b)
       let q22 := log q21
       let q23 := Money.scale 2500 q22
       let q24 := q20 + q23
       have q25 := Money.payRight _ _ _ q24 _ (Money.payRight _ _ _ q18 _ q16)
       have q26 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 70610000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0)))) _ q25
       let q27 := q12⁻¹
       let q28 := log q27
       let q29 := q17 * q2
       let q30 := Money.scale 2500 (log q29)
       let q31 := q21 * q29
       let q32 := log q31
       let q33 := Money.scale 2500 q32
       let q34 := q30 + q33
       let q35 := Money.scale 2500 (log (Money.NormLemma.qp 7 0)) + Money.scale 2500 q28 + q34
       let q36 := q27 * q31
       let q37 := Money.scale 2500 (log q36)
       let q38 := Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0 * q36
       let q39 := log q38
       let q40 := q37 + Money.scale 2500 q39
       let q41 := Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935 * q2
       let q42 := log q41
       let q43 := Money.scale 5000 q42
       let q44 := q40 + (q43 + (Money.scale 5000 (log (Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935)) + Money.scale 5000 (log
         (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0))))
       let q45 := q35 + q44
       have q46 := Money.payNeg _ _ _ _ (Money.payLeft _ _ _ q45 _ q26)
       have q47 := Money.payRight _ _ _ (Money.scale 2500 (log (Money.NormLemma.qp 7 0))) _ (Money.payLeaf 2500 2500 q28)
       have q48 := Money.payLeft _ _ _ q44 _ (Money.payLeft _ _ _ q34 _ q47)
       let q49 := q24 + (q18 + (Money.scale 5000 q13 + q15))
       let q50 := Money.scale 48045692 1 + Money.scale 70610000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + q49
       have q51 := Money.payLe _ _ _ _ _ _ q46 (Money.payRight _ _ _ q50 _ q48) (@Money.flipEq q28 _ (@log_inv q12))
       have q52 := Money.payLeft _ _ _ (Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) _ (Money.payLeaf 2500 5000 (log 1))
       have q53 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 70610000 (log (Money.NormLemma.qp 1 0))) _ q52
       let q54 := Money.scale 5000 q28
       let q55 := Money.scale 2500 (log (Money.NormLemma.qp 7 0)) + q54
       let q56 := q55 + q34
       have q57 := Money.payLeft _ _ _ (q56 + (q40 + (q43 + (Money.scale 5000 (log (Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935)) + Money.scale 10000 (log
         (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)))))) _ (Money.payLeft _ _ _ q49 _ q53)
       have q58 := Money.payLeaf 5000 5000 (log (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0))
       have q59 := Money.payRight _ _ _ (Money.scale 5000 (log (Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935))) _ q58
       have q60 := Money.payRight _ _ _ q40 _ (Money.payRight _ _ _ q43 _ q59)
       have q61 := Money.payRight _ _ _ q50 _ (Money.payRight _ _ _ q56 _ q60)
       have q62 := Money.payPlus _ _ _ _ _ _ q57 (Money.payNeg _ _ _ _ q61)
       have q63 := Money.payLeaf 5000 5000 (log (Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935))
       have q64 := Money.payLeft _ _ _ (Money.scale 10000 (log (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0))) _ q63
       have q65 := Money.payRight _ _ _ q40 _ (Money.payRight _ _ _ q43 _ q64)
       let q66 := Money.scale 48045692 1 + Money.scale 70610000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 2500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + q49
       have q67 := Money.payRight _ _ _ q66 _ (Money.payRight _ _ _ q56 _ q65)
       have q68 := Money.payLe _ _ _ _ _ _ q62 q67 (@Money.flipEq _ _ (@Money.LogConst.ratLog 0 115792089237316195423570985008687907853269984665640564039457584007913129639935))
       have q69 := Money.payRight _ _ _ (Money.scale 10000 (log (Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935))) _ q58
       have q70 := Money.payRight _ _ _ q40 _ (Money.payRight _ _ _ q43 _ q69)
       have q71 := Money.payRight _ _ _ q66 _ (Money.payRight _ _ _ q56 _ q70)
       have q72 := Money.payLeaf 70610000 1280000 (log (Money.NormLemma.qp 1 0))
       have q73 := Money.payRight _ _ _ (Money.scale 48045692 1) _ q72
       have q74 := Money.payLeft _ _ _ (Money.scale 2500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) _ q73
       let q75 := q40 + (q43 + (Money.scale 10000 (log (Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935)) + Money.scale 5000 (log
         (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0))))
       let q76 := q56 + q75
       have q77 := Money.payLeft _ _ _ q76 _ (Money.payLeft _ _ _ q49 _ q74)
       have q78 := Money.payScale 5000 256 (q66 + q76) (Money.scale 48045692 1 + Money.scale 71890000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 2500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + q49 + q76) (log (Money.NormLemma.qp 1 0)) q77
       have q79 := Money.payPlus _ _ _ _ _ _ q78 (@Money.payLeft 5000 _ _ q76 _ (@Money.payLeft 5000 _ _ q49 _ (@Money.payRight 5000 _ _ _ _ q52)))
       have q80 := Money.payLe _ _ _ _ _ _ q71 q79 (@Money.weakenEq _ _ (@Money.LogConst.splitLog 115792089237316195423570985008687907853269984665640564039457584007913129639935 1 256 0 rfl))
       have q81 := Money.payLeaf 0 2500 (log (Money.NormLemma.qp 7 0))
       have q82 := Money.payLeft _ _ _ q34 _ (Money.payLeft _ _ _ q54 _ q81)
       let q83 := Money.scale 48045692 1 + Money.scale 71890000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + q49
       have q84 := Money.payRight _ _ _ q83 _ (Money.payLeft _ _ _ q75 _ q82)
       have q85 := Money.payLeaf 71890000 7500 (log (Money.NormLemma.qp 1 0))
       have q86 := Money.payRight _ _ _ (Money.scale 48045692 1) _ q85
       have q87 := Money.payLeft _ _ _ (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) _ q86
       let q88 := Money.scale 0 (log (Money.NormLemma.qp 7 0)) + q54 + q34 + q75
       have q89 := Money.payLeft _ _ _ q88 _ (Money.payLeft _ _ _ q49 _ q87)
       let q90 := Money.scale 48045692 1 + Money.scale 71897500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + q49 + q88
       have q91 := Money.payScale 2500 3 (q83 + q88) q90 (log (Money.NormLemma.qp 1 0)) q89
       have q92 := Money.payLeft _ _ _ (Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) _ (Money.payLeaf 7500 2500 (log 1))
       have q93 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 71897500 (log (Money.NormLemma.qp 1 0))) _ q92
       have q94 := Money.payLeft _ _ _ q88 _ (Money.payLeft _ _ _ q49 _ q93)
       have q95 := Money.payLe _ _ _ _ _ _ q84 (Money.payPlus _ _ _ _ _ _ q91 q94) (@Money.weakenEq _ _ (@Money.LogConst.splitLog 7 1 3 0 rfl))
       have q96 := Money.stepLL _ _ _ (Money.stepLL _ _ _ q51 q68) (Money.stepLL _ _ _ q80 q95)
       have q97 := Money.payLeaf 70597500 1300000 (log (Money.NormLemma.qp 1 0))
       have q98 := Money.payRight _ _ _ (Money.scale 48045692 1) _ q97
       have q99 := Money.payLeft _ _ _ (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) _ q98
       have q100 := Money.payLeft _ _ _ q88 _ (Money.payLeft _ _ _ q49 _ q99)
       have q101 := Money.payScale 2500 520 (Money.scale 48045692 1 + Money.scale 70597500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + q49 + q88) q90 (log
         (Money.NormLemma.qp 1 0)) q100
       have q102 := Money.payLeaf 2500 2500 (log (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))
       have q103 := Money.payRight _ _ _ (Money.scale 7500 (log 1)) _ q102
       have q104 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 70597500 (log (Money.NormLemma.qp 1 0))) _ q103
       have q105 := Money.payLeft _ _ _ q88 _ (Money.payLeft _ _ _ q49 _ q104)
       have q106 := Money.payLe _ _ _ _ _ _ (Money.payPlus _ _ _ _ _ _ q101 q94) q105 (@Money.flipEq _ _
         (@Money.LogConst.splitLog 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 1 520 0 rfl))
       have q107 := Money.payLeft _ _ _ q23 _ (Money.payLeaf 7500 2500 q19)
       let q108 := Money.scale 2500 q13
       let q109 := q108 + q15
       let q110 := q18 + q109
       have q111 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 70597500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 5000 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0)))) _ (Money.payLeft _ _ _ q110 _ q107)
       have q112 := Money.payLeft _ _ _ q23 _ (Money.payLeaf 10000 2500 q19)
       have q113 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 70597500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 5000 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0)))) _ (Money.payLeft _ _ _ q110 _ q112)
       have q114 := Money.payPlus _ _ _ _ _ _ (Money.payLeft _ _ _ q88 _ q111) (Money.payLeft _ _ _ q88 _ q113)
       have q115 := Money.Translate.n_lt _ _ _ _ Money.Translate.nzero (Money.NormLemma.rr q2)
       have q116 := Money.Translate.yes _ _ q115 (@Nat.card_pos _ qi2 qi1)
       have q117 := Money.DB.mulLogP _ _ (Money.DB.mulPP _ _ q116 q116)
       have q118 := Money.payLe _ _ _ _ _ _ (@Money.payLeft 2500 _ _ q88 q13 (@Money.payRight 2500 _ q49 _ q13 q25)) q114 (Money.weakenEq _ _ q117)
       have q119 := Money.payRight _ _ _ (Money.scale 12500 q19 + q23) _ (@Money.payRight 2500 _ q109 q18 _ (@Money.payRight 2500 _ q15 q108 _ (@Money.payLeaf 0 2500 _)))
       have q120 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 70597500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 5000 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0)))) _ q119
       have q121 := Money.payLeft _ _ _ q23 _ (Money.payLeaf 12500 2500 q19)
       let q122 := q108 + Money.scale 0 (log q14)
       let q123 := q18 + q122
       have q124 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 70597500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 5000 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0)))) _ (Money.payLeft _ _ _ q123 _ q121)
       have q125 := Money.payPlus _ _ _ _ _ _ (@Money.payRight 2500 q88 q76 _ _ (Money.payLeft _ _ _ q75 _ q82)) (Money.payLeft _ _ _ q76 _ q124)
       have q126 := Money.DB.Same.pos (Money.DB.scaleSame 7 0 q2) q116
       have q127 := Money.payLe _ _ _ _ _ _ (Money.payLeft _ _ _ q88 _ q120) q125 (Money.weakenEq _ _ (Money.DB.mulLogP _ _ q126))
       have q128 := Money.payLeft _ _ _ (Money.scale 5000 (log (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0))) _ q63
       have q129 := Money.payRight _ _ _ q40 _ (Money.payRight _ _ _ q43 _ q128)
       let q130 := Money.scale 48045692 1 + Money.scale 70597500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 5000 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + (Money.scale 10000 q19 + q23 + q123)
       have q131 := Money.payRight _ _ _ q130 _ (Money.payRight _ _ _ q56 _ q129)
       have q132 := Money.payLeft _ _ _ q23 _ (Money.payLeaf 10000 5000 q19)
       have q133 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 70597500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 5000 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0)))) _ (Money.payLeft _ _ _ q123 _ q132)
       have q134 := Money.payPlus _ _ _ _ _ _ q131 (Money.payLeft _ _ _ q76 _ q133)
       have q135 := Money.payLeft _ _ _ (Money.scale 5000 (log (Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935)) + Money.scale 5000 (log
         (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0))) _ (Money.payLeaf 5000 5000 q42)
       have q136 := Money.payRight _ _ _ q56 _ (Money.payRight _ _ _ q40 _ q135)
       have q137 := Money.flipEq _ _ (@Money.DB.mulLogP _ q2 (@Money.DB.Same.pos q2 q41 (@Money.DB.scaleSame 0 115792089237316195423570985008687907853269984665640564039457584007913129639935 q2) q116))
       have q138 := Money.payLe _ _ _ _ _ _ q134 (Money.payRight _ _ _ q130 _ q136) q137
       have q139 := Money.stepLL _ _ _ (Money.stepLL _ _ _ q106 q118) (Money.stepLL _ _ _ q127 q138)
       have q140 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 70597500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 5000 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0)))) _ (@Money.payRight 2500 _ q123 q24 _
         (@Money.payLeft 2500 _ q18 q122 _ (@Money.payLeaf 0 2500 _)))
       let q141 := Money.scale 10000 q42 + (Money.scale 5000 (log (Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935)) + Money.scale 5000 (log
         (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)))
       let q142 := q40 + q141
       let q143 := q56 + q142
       have q144 := Money.payPlus _ _ _ _ _ _ (Money.payLeft _ _ _ q143 _ q140) (@Money.payLeft 2500 _ q130 q143 q19 (@Money.payRight 2500 _ _ _ q19 (@Money.payLeft 2500 q24 _ q123 q19 q107)))
       have q145 := Money.payLeft _ _ _ q33 _ (Money.payLeaf 2500 2500 (log q29))
       have q146 := Money.payLeft _ _ _ q142 _ (Money.payRight _ _ _ q55 _ q145)
       let q147 := Money.scale 0 (log q17)
       let q148 := q147 + q122
       have q149 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 70597500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 5000 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + (q24 + q148)) _ q146
       have q150 := (by linarith : (q2 / Nat.cast (2 ^ 256) = q2 * (Nat.cast (2 ^ 256))⁻¹ :))
       have q151 := Money.NormLemma.tr _ _ _ (Money.Translate.rpowN (Nat.cast 2) 256) (@Money.NormLemma.tr _ _ _ (@Money.NormLemma.co₂ _ _ _ _ _ (@Money.NormLemma.qp_nat 1) (@Money.NormLemma.qp_nat 255)) (@Money.NormLemma.tr _ _ _
         (@Money.NormLemma.rpnat _ 255) (@Money.NormLemma.qp_pow 1 0 256 115792089237316195423570985008687907853269984665640564039457584007913129639935 0 rfl)))
       have q152 := Money.NormLemma.tr _ _ _ (Money.Translate.npow 2 256) q151
       have q153 := Money.NormLemma.qp_inv 115792089237316195423570985008687907853269984665640564039457584007913129639935 0
       have q154 := Money.NormLemma.tr _ _ _ (Money.NormLemma.co Inv.inv _ _ q152) q153
       have q155 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.rr q2) q154
       have q156 := Money.NormLemma.tr _ _ _ q155 (@Money.NormLemma.ticomm q2 _)
       have q157 := Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ (Money.NormLemma.tr _ _ _ q150 q156)
       have q158 := Money.NormLemma.tr _ _ _ (Money.Translate.ndiv (Nat.card I) (2 ^ 256 :)) q157
       have q159 := Money.stepLT _ _ _ (Money.Translate.nn _ _ q158) (@Money.Translate.yes _ _ (@Money.Translate.n_lt _ _ _ q17 q158 (@Money.NormLemma.rr q17)) (@And.left _ _ he))
       have q160 := Money.DB.mulLogP _ _ (Money.DB.mulPP _ _ q159 q116)
       have q161 := Money.payLe _ _ _ _ _ _ q144 q149 (Money.flipEq _ _ q160)
       have q162 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 70597500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 5000 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0)))) _ (@Money.payLeft 2500 _ q24 q148 q22
         (@Money.payRight 2500 _ q23 q20 q22 (@Money.payLeaf 0 2500 q22)))
       have q163 := Money.payPlus _ _ _ _ _ _ (Money.payLeft _ _ _ q143 _ q162) q149
       have q164 := Money.payRight 2500 q33 (Money.scale 5000 q32) q30 q32 (Money.payLeaf 2500 2500 q32)
       have q165 := Money.payLeft _ _ _ q142 _ (Money.payRight _ _ _ q55 _ q164)
       let q166 := q20 + Money.scale 0 q22
       let q167 := q166 + q148
       let q168 := Money.scale 48045692 1 + Money.scale 70597500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 5000 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + q167
       have q169 := Money.stepLT _ _ _ (Money.Translate.nn _ _ q158) (@Money.Translate.yes _ _ (@Money.Translate.n_lt _ _ _ q21 q158 (@Money.NormLemma.rr q21)) (@And.right _ _ he))
       have q170 := Money.DB.mulPP _ _ q169 (Money.DB.mulPP _ _ q159 q116)
       have q171 := Money.payLe _ _ _ _ _ _ q163 (Money.payRight _ _ _ q168 _ q165) (Money.flipEq _ _ (Money.DB.mulLogP _ _ q170))
       have q172 := Money.payRight _ _ _ q35 _ (@Money.payLeft 2500 q40 _ q141 _ (@Money.payLeft 2500 q37 _ _ _ (@Money.payLeaf 2500 2500 _)))
       have q173 := Money.DB.Same.pos (Money.DB.invSame q12) (Money.DB.mulPP _ _ q116 q116)
       have q174 := Money.DB.mulLogP _ _ (Money.DB.mulPP _ _ q173 q170)
       have q175 := Money.payLe _ _ _ _ _ _ (@Money.payPlus 2500 _ _ _ q28 q32 (@Money.payRight 2500 _ q143 q168 q28 (@Money.payLeft 2500 q35 q56 q142 q28 (Money.payLeft _ _ _ q34 _ q47))) (Money.payRight _ _ _ q168 _ q165))
         (Money.payRight _ _ _ q168 _ q172) (Money.flipEq _ _ q174)
       have q176 := Money.payRight _ _ _ q35 _ (@Money.payLeft 2500 q40 _ q141 q39 (@Money.payRight 2500 _ _ q37 q39 (@Money.payLeaf 2500 2500 q39)))
       let q177 := Money.scale 48045692 1 + Money.scale 70597500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + q167
       have q178 := Money.flipEq _ _ (@Money.DB.mulLogP _ q36 (@Money.DB.Same.pos q36 q38
         (@Money.DB.scaleSame 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0 q36) (Money.DB.mulPP _ _ q173 q170)))
       have q179 := Money.payLe _ _ _ _ _ _ (@Money.payPlus 2500 _ _ _ _ _ (@Money.payLeft 2500 _ q168 _ _ (@Money.payLeft 2500 _ _ q167 _ q104)) (Money.payRight _ _ _ q168 _ q172)) (Money.payRight _ _ _ q177 _ q176) q178
       have q180 := Money.stepLL _ _ _ (Money.stepLL _ _ _ q161 q171) (Money.stepLL _ _ _ q175 q179)
       have q181 := Money.payLeft _ _ _ (Money.scale 70597500 (log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 0 48045692 1)
       have q182 := Money.payLeft _ _ _ (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) _ q181
       let q183 := q35 + (q37 + Money.scale 5000 q39 + q141)
       have q184 := Money.payLeft _ _ _ q183 _ (Money.payLeft _ _ _ q167 _ q182)
       let q185 := Money.scale 0 1 + Money.scale 70597500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + q167 + q183
       have q186 := Money.payScale 6932 6931 q185 (q177 + q183) 1 q184
       have q187 := Money.payLeaf 70597500 69320000 (log (Money.NormLemma.qp 1 0))
       have q188 := Money.payLeft _ _ _ (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) _ (Money.payRight _ _ _
         (Money.scale 0 1) _ q187)
       have q189 := Money.payLeft _ _ _ q183 _ (Money.payLeft _ _ _ q167 _ q188)
       let q190 := Money.scale 0 1 + Money.scale 139917500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + q167 + q183
       have q191 := Money.payScale 6932 10000 q185 q190 (log (Money.NormLemma.qp 1 0)) q189
       have q192 := Money.payLt _ _ _ _ _ _ q186 q191 Money.LogConst.lower
       have q193 := Money.payLeaf 70607500 69310000 (log (Money.NormLemma.qp 1 0))
       have q194 := Money.payLeft _ _ _ (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) _ (Money.payRight _ _ _
         (Money.scale 0 1) _ q193)
       have q195 := Money.payLeft _ _ _ q183 _ (Money.payLeft _ _ _ q167 _ q194)
       let q196 := Money.scale 0 1 + Money.scale 70607500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + q167 + q183
       have q197 := Money.payScale 6931 10000 q196 q190 (log (Money.NormLemma.qp 1 0)) q195
       have q198 := Money.payLeft _ _ _ (Money.scale 70607500 (log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 0 48045692 1)
       have q199 := Money.payLeft _ _ _ (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) _ q198
       have q200 := Money.payLeft _ _ _ q183 _ (Money.payLeft _ _ _ q167 _ q199)
       have q201 := Money.payScale 6931 6932 q196 (Money.scale 48045692 1 + Money.scale 70607500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + q167 + q183) 1 q200
       have q202 := Money.payLt _ _ _ _ _ _ q197 q201 Money.LogConst.upper
       have q203 := Money.payRight _ _ _ q147 _ (@Money.payRight 2500 _ q15 q108 _ (@Money.payLeaf 0 2500 _))
       have q204 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 70607500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0)))) _ (Money.payRight _ _ _ q166 _ q203)
       let q205 := q35 + q142
       have q206 := Money.DB.scaleSame 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0 q36
       have q207 := Money.DB.Same.pos q206 (Money.DB.mulPP _ _ q173 q170)
       let q209 := -q14
       let q211 := -q38
       let q214 := Money.scale 1 q209
       have q215 := Money.payLeft _ _ _ q214 _ (Money.payLeaf 1 1 q14)
       let q216 := Money.scale 1 q38
       let q217 := Money.scale 1 q211
       have q218 := Money.payNeg _ _ _ _ (Money.payRight _ _ _ (q216 + q217) _ q215)
       let q220 := Money.scale 0 q211
       have q221 := Money.payLeft _ _ _ q220 _ (Money.payLeaf 0 1 q38)
       let q222 := Money.scale 2 q14
       let q223 := Money.scale 2 q209
       let q224 := q222 + q223
       have q225 := Money.payNeg _ _ _ _ (Money.payLeft _ _ _ q224 _ q221)
       have q227 := Money.payRight _ _ _ q222 _ (Money.payLeaf 1 1 q209)
       let q228 := q222 + q214
       let q229 := Money.scale 0 q38
       let q230 := q229 + q220
       have q231 := Money.payRight _ _ _ q229 _ (Money.payLeaf 0 1 q211)
       have q232 := Money.payLeft 1 q230 (q229 + q217) q228 q211 q231
       have q237 := fun (q208 : q209 = q209) (q210 : q211 = q211) (q212 : q209 < q211) => have q219 := (Money.payLe _ _ _ _ _ _ q218 (@Money.payRight 1 _ _ _ q209 (@Money.payRight 1 q214 _ _ q209 (@Money.payLeaf 1 1 q209)))
         (Money.flipEq _ _ q208) :); have q226 := (Money.payLe _ _ _ _ _ _ (@Money.payLeft 1 _ _ _ q211 (@Money.payRight 1 _ q217 q216 q211 (@Money.payLeaf 0 1 q211))) q225 (Money.weakenEq _ _ q210) :); have q233 := (Money.payLt _ _ _ _ _ _
         (Money.payRight 1 q228 q224 q230 q209 q227) q232 q212 :); have q236 := (fun (q213 : q14 ≤ q38) => have q234 := (Money.stepTL _ _ _ q233 (@Money.payLe 1 _ _ _ q14 q38 (@Money.payRight 1 _ q228 _ q14 q215) (@Money.payLeft 1 _ _ _ q38
         (@Money.payLeft 1 q229 q216 q217 q38 (Money.payLeaf 0 1 q38))) q213) :); have q235 := (Money.stepLT _ _ _ (Money.stepLL _ _ _ q219 q226) q234 :); (Money.crash _ q235 :) :); (Money.refuteLe _ _ q236 :)
       have q238 := Money.NormLemma.tr _ _ _ (Money.Translate.rpowN (Nat.cast 2) 520) (@Money.NormLemma.tr _ _ _ (@Money.NormLemma.co₂ _ _ _ _ _ (@Money.NormLemma.qp_nat 1) (@Money.NormLemma.qp_nat 519)) (@Money.NormLemma.tr _ _ _
         (@Money.NormLemma.rpnat _ 519) (@Money.NormLemma.qp_pow 1 0 520 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0 rfl)))
       have q239 := Money.NormLemma.tr _ _ _ (Money.Translate.npow 2 520) q238
       have q240 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ q239 (Money.NormLemma.rr q2)
       have q241 := Money.NormLemma.tr _ _ _ (Money.Translate.nmul (2 ^ 520 :) (Nat.card I)) q240
       have q242 := Money.NormLemma.tr _ _ _ (Money.Translate.nmul (pop a) (pop b)) (Money.NormLemma.ticomm q17 q21)
       have q243 := Money.NormLemma.co Inv.inv _ _ (Money.Translate.nmul (Nat.card I) (Nat.card I))
       let q244 := q21 * q17
       have q245 := Money.NormLemma.tr (q7 * q9⁻¹) (q244 * q27) (q27 * q244) (Money.NormLemma.co₂ HMul.hMul _ _ _ _ q242 q243) (Money.NormLemma.ticomm q244 q27)
       have q246 := Money.NormLemma.tr _ _ _ (Money.Translate.rdiv q7 q9) q245
       have q247 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ q241 (Money.NormLemma.co Neg.neg _ _ q246)
       have q248 := Money.NormLemma.tr _ _ _ (@Money.NormLemma.ticomm q2 _) (@Money.NormLemma.tr _ _ q36 (@Money.NormLemma.tiass q27 q244 q2) (@Money.NormLemma.co₂ _ q27 q27 _ q31 (@Money.NormLemma.rr q27)
         (@Money.NormLemma.tiass q21 q17 q2)))
       have q249 := Money.NormLemma.rr (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0)
       have q250 := Money.NormLemma.tr _ _ _ (@Money.NormLemma.tiass _ q2 _) (Money.NormLemma.co₂ HMul.hMul _ _ _ _ q249 q248)
       have q251 := Money.NormLemma.tr _ _ _ (@Money.NormLemma.tineg' _ _) (Money.NormLemma.co Neg.neg _ _ q250)
       have q252 := Money.NormLemma.co Neg.neg _ _ (Money.NormLemma.qp_nat 7)
       have q253 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ q252 (Money.NormLemma.rr q2)
       have q254 := Money.NormLemma.tineg (Money.NormLemma.qp 7 0) q2
       have q255 := Money.Translate.r_le _ _ _ _ (Money.NormLemma.tr _ _ _ q247 q251) (Money.NormLemma.tr _ _ _ q253 q254)
       have q260 := Money.payRight _ _ _ q35 _ (@Money.payRight 2500 _ q141 q40 q42 (@Money.payLeft 2500 _ _ _ q42 (@Money.payLeaf 7500 2500 q42)))
       have q261 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 70607500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + (q166 + (q147 + q109))) _ q260
       have q262 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 70607500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0)))) _ (@Money.payRight 2500 _ q110 q166 _
         (@Money.payLeft 2500 q147 q18 q109 _ (@Money.payLeaf 0 2500 _)))
       have q263 := Money.payLeft _ _ _ (q35 + (q40 + (Money.scale 7500 q42 + (Money.scale 5000 (log (Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935)) + Money.scale 5000 (log
         (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)))))) _ q262
       have q264 := Money.DB.scaleSame 0 115792089237316195423570985008687907853269984665640564039457584007913129639935 q2
       let q266 : ℝ := Int.cast ⌊q41⌋
       let q267 := q266 + 1
       let q270 := Money.scale 1 q41
       have q271 := Money.payRight _ _ _ q270 _ (Money.payLeaf 0 1 q266)
       let q272 := Money.scale 0 1 + Money.scale 1 q17
       have q273 := Money.payLeft _ _ _ (Money.scale 1 q17) _ (Money.payLeaf 0 1 1)
       have q274 := Money.payLeft _ _ _ (q270 + Money.scale 1 q266) _ q273
       have q275 := Money.payPlus _ _ _ _ _ _ (Money.payRight _ _ _ q272 _ q271) q274
       have q277 := Money.payRight _ _ _ (Money.scale 0 1) _ (Money.payLeaf 1 1 q17)
       let q278 := Money.scale 0 q266
       have q279 := Money.payLeft _ _ _ q278 _ (Money.payLeaf 1 1 q41)
       have q283 := fun (q265 : q267 ≤ q17) (q268 : q41 < q267) => have q276 := (Money.payLe _ _ _ _ _ _ q275 (@Money.payLeft 1 q272 _ _ q17 (@Money.payRight 1 _ _ _ q17 (@Money.payLeaf 1 1 q17))) q265 :); have q282 := (fun
         (q269 : q17 ≤ q41) => have q280 := (Money.payLe _ _ _ _ _ _ (Money.payLeft _ _ _ (q270 + q278) _ q277) (Money.payRight _ _ _ q272 _ q279) q269 :); have q281 := (Money.stepLT _ _ _ q280 (@Money.payLt 0 _ _ _ q41 q267
         (Money.payRight _ _ _ q272 _ q279) q275 q268) :); (Money.crash _ (Money.stepLT _ _ _ q276 q281) :) :); (Money.refuteLe _ _ q282 :)
       have q284 := Money.Translate.n_gap _ _ _ _ q158 (Money.NormLemma.rr q17) (@Money.Translate.yes _ _ (@Money.Translate.n_lt _ _ q266 q17 q158 (Money.NormLemma.rr q17)) (@And.left _ _ he))
       have q285 := Money.protectCut _ q283 q284 (Money.DB.floorB q41)
       have q286 := Money.Bridge.cmpLt _ _ _ (Money.Bridge.right q41) _ _ _ (Money.Bridge.right q17) (Money.DB.Same.pos q264 q116) q285
       have q287 := Money.payLeft _ _ _ (Money.scale 5000 (log (Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935)) + Money.scale 5000 (log
         (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0))) _ (Money.payLeaf 5000 2500 q42)
       have q288 := Money.payRight _ _ _ q35 _ (Money.payRight _ _ _ q40 _ q287)
       let q289 := q166 + q110
       let q290 := Money.scale 48045692 1 + Money.scale 70607500 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + q289
       have q291 := Money.payLeaf 70607500 2500 (log (Money.NormLemma.qp 1 0))
       have q292 := Money.payRight _ _ _ (Money.scale 48045692 1) _ q291
       have q293 := Money.payLeft _ _ _ (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) _ q292
       have q294 := Money.payLeft _ _ _ q45 _ (Money.payLeft _ _ _ q289 _ q293)
       have q295 := Money.payScale 2500 1 (q290 + q45) (Money.scale 48045692 1 + Money.scale 70610000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0))) + q289 + q45) (log
         (Money.NormLemma.qp 1 0)) q294
       have q296 := Money.payRight _ _ _ q20 _ (Money.payLeaf 0 2500 q22)
       have q297 := Money.payRight 2500 q289 (q24 + q110) (Money.scale 48045692 1 + Money.scale 70610000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 7500 (log 1) + Money.scale 2500 (log
         (Money.NormLemma.qp 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0)))) q22 (Money.payLeft _ _ _ q110 _ q296)
       have q298 := Money.payPlus _ _ _ _ _ _ q295 (Money.payLeft _ _ _ q45 _ q297)
       have q299 := Money.Bridge.dyadic _ _ _ (Money.Bridge.right q21) 1
       let q301 := Money.scale 1 q14
       let q302 := Money.scale 8 q2
       let q305 := Money.scale 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528576 q36
       let q313 := Money.scale 1852673427797059126777135760139006525652319754650249024631321344126610074238976 q266
       let q314 := Money.scale 1852673427797059126777135760139006525652319754650249024631321344126610074238976 q41 + q313
       let q315 := q214 + q314
       have q316 := Money.payLeft _ _ _ q315 _ (@Money.payRight 1 _ q301 q217 q14 (@Money.payLeaf 0 1 q14))
       let q317 := Money.scale 1852673427797059126777135760139006525652319754650249024631321344126610074238976 1 + q302
       let q318 := Money.scale 1852673427797059126777135760139006525652319754650249024631321344126610074238976 q21
       let q319 := q305 + q216
       let q320 := q318 + q319
       let q321 := q317 + q320
       let q322 := q217 + Money.scale 0 q14 + q315
       let q323 := q321 + q322
       let q324 := q217 + q301
       let q325 := q324 + q315
       have q326 := Money.payScale 1 1 q323 (q321 + q325) q14 (Money.payRight _ _ _ q321 _ q316)
       have q327 := Money.payLeft _ _ _ q322 _ (@Money.payLeft 8 q317 _ q320 q2 (@Money.payRight 8 q302 _ _ q2 (@Money.payLeaf 8 8 q2)))
       let q328 := Money.scale 1852673427797059126777135760139006525652319754650249024631321344126610074238976 1 + Money.scale 16 q2
       let q329 := q328 + q320
       have q332 := Money.payRight _ _ _ q328 _ (@Money.payRight 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528576 _ q319 q318 q36
         (@Money.payLeft 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528576 _ q305 q216 q36
         (@Money.payLeaf 0 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528576 q36)))
       let q333 := q223 + q314
       let q334 := q324 + q333
       let q335 := Money.scale 0 q36
       let q336 := q318 + (q335 + q216)
       let q337 := q328 + q336
       let q338 := q337 + q334
       have q339 := Money.payScale 1 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528576 q338 (q329 + q334) q36
         (Money.payLeft _ _ _ q334 _ q332)
       have q340 := Money.payRight _ _ _ q328 _ (@Money.payRight 1 _ _ q318 q38 (@Money.payRight 1 q216 _ q335 q38 (@Money.payLeaf 1 1 q38)))
       let q341 := q328 + (q318 + (q335 + Money.scale 2 q38))
       have q342 := Money.payScale 1 1 q338 (q341 + q334) q38 (Money.payLeft _ _ _ q334 _ q340)
       have q345 := Money.payRight _ _ _ (Money.scale 1852673427797059126777135760139006525652319754650249024631321344126610074238976 1) _ (Money.payLeaf 8 8 q2)
       let q346 := q220 + q301
       let q347 := q346 + q333
       have q348 := Money.payLeft _ _ _ q347 _ (Money.payLeft _ _ _ q336 _ q345)
       let q349 := q317 + q336
       let q350 := q349 + q347
       have q351 := Money.payRight _ _ _ q346 _ (@Money.payRight 926336713898529563388567880069503262826159877325124512315660672063305037119488 q314 _ q223 q41
         (@Money.payLeft 926336713898529563388567880069503262826159877325124512315660672063305037119488 _ _ q313 q41
         (@Money.payLeaf 1852673427797059126777135760139006525652319754650249024631321344126610074238976 926336713898529563388567880069503262826159877325124512315660672063305037119488 q41)))
       let q352 := Money.scale 2779010141695588690165703640208509788478479631975373536946982016189915111358464 q41
       let q353 := q352 + q313
       have q354 := Money.payScale 8 115792089237316195423570985008687907853269984665640564039457584007913129639936 q350 (q349 + (q346 + (q223 + q353))) q41 (Money.payRight _ _ _ q349 _ q351)
       have q359 := Money.payRight _ _ _ q324 _ (@Money.payRight 1852673427797059126777135760139006525652319754650249024631321344126610074238976 _ q353 q214 q266
         (@Money.payRight 1852673427797059126777135760139006525652319754650249024631321344126610074238976 q278 q313 q352 q266 (@Money.payLeaf 0 1852673427797059126777135760139006525652319754650249024631321344126610074238976 q266)))
       let q360 := Money.scale 0 1 + q302
       have q361 := Money.payLeaf 0 1852673427797059126777135760139006525652319754650249024631321344126610074238976 1
       have q362 := Money.payLeft _ _ _ q336 _ (Money.payLeft _ _ _ q302 _ q361)
       have q363 := Money.payLeft _ _ _ (q324 + (q214 + q353)) _ q362
       have q364 := Money.payPlus _ _ _ _ _ _ (Money.payRight _ _ _ (q360 + q336) _ q359) q363
       let q365 := q324 + (q214 + (q352 + q278))
       have q366 := Money.payLeft _ _ _ q365 _ (@Money.payRight 1852673427797059126777135760139006525652319754650249024631321344126610074238976 q336 _ q360 q21
         (@Money.payLeft 1852673427797059126777135760139006525652319754650249024631321344126610074238976 q318 _ _ q21
         (@Money.payLeaf 1852673427797059126777135760139006525652319754650249024631321344126610074238976 1852673427797059126777135760139006525652319754650249024631321344126610074238976 q21)))
       have q368 := Money.payLeaf 0 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528576 q36
       let q369 := Money.scale 3705346855594118253554271520278013051304639509300498049262642688253220148477952 q21
       have q370 := Money.payRight _ _ _ q369 _ (Money.payLeft _ _ _ q216 _ q368)
       have q371 := Money.payLeft _ _ _ q365 _ (Money.payRight _ _ _ q360 _ q370)
       have q373 := Money.payLeft _ _ _ q365 _ (@Money.payRight 1852673427797059126777135760139006525652319754650249024631321344126610074238976 q320 _ q360 q21
         (@Money.payLeft 1852673427797059126777135760139006525652319754650249024631321344126610074238976 q318 q369 q319 q21
         (@Money.payLeaf 1852673427797059126777135760139006525652319754650249024631321344126610074238976 1852673427797059126777135760139006525652319754650249024631321344126610074238976 q21)))
       let q374 := q360 + q320
       have q375 := Money.payScale 926336713898529563388567880069503262826159877325124512315660672063305037119488 2 (q374 + q365) (q360 + (q369 + q319) + q365) q21 q373
       have q376 := Money.payLeaf 2779010141695588690165703640208509788478479631975373536946982016189915111358464 926336713898529563388567880069503262826159877325124512315660672063305037119488 q41
       have q377 := Money.payRight _ _ _ q214 _ (Money.payLeft _ _ _ q278 _ q376)
       have q378 := Money.payRight _ _ _ q374 _ (Money.payRight _ _ _ q324 _ q377)
       have q379 := Money.payLeaf 1852673427797059126777135760139006525652319754650249024631321344126610074238976 1852673427797059126777135760139006525652319754650249024631321344126610074238976 q41
       have q380 := Money.payRight _ _ _ q214 _ (Money.payLeft _ _ _ q278 _ q379)
       have q381 := Money.payRight _ _ _ q374 _ (Money.payRight _ _ _ q324 _ q380)
       have q382 := Money.payRight _ _ _ q324 _ (@Money.payRight 1852673427797059126777135760139006525652319754650249024631321344126610074238976 _ q314 q214 q266
         (@Money.payRight 1852673427797059126777135760139006525652319754650249024631321344126610074238976 q278 q313 _ q266 (@Money.payLeaf 0 1852673427797059126777135760139006525652319754650249024631321344126610074238976 q266)))
       have q383 := Money.payLeft _ _ _ q320 _ (Money.payLeft _ _ _ q302 _ q361)
       have q384 := Money.payPlus _ _ _ _ _ _ (Money.payRight _ _ _ q374 _ q382) (Money.payLeft _ _ _ q325 _ q383)
       have q388 := fun (q300 : q301 = q302) (q303 : q209 = q209) (q304 : q216 = q305) (q306 : q211 = q211) (q307 : Money.scale 115792089237316195423570985008687907853269984665640564039457584007913129639936 q41 = Money.scale 1 q2)
         (q308 : q209 < q211) (q309 : q267 ≤ q21) (q310 : 0 < q36) (q311 : q41 < q267) => have q330 := (Money.payLe _ _ _ _ _ _ q326 (Money.payScale 1 8 q323 (q329 + q322) q2 q327) (Money.weakenEq _ _ q300) :);
         have q331 := (Money.payLe _ _ _ _ _ _ (@Money.payNeg 1 _ _ q14 (@Money.payRight 1 q322 q325 q329 q14 q316)) (@Money.payRight 1 q325 _ q329 q209 (@Money.payRight 1 q315 _ q324 q209 (@Money.payLeft 1 q214 q223 q314 q209
         (Money.payLeaf 1 1 q209)))) (Money.flipEq _ _ q303) :); have q343 := (Money.payLe _ _ _ _ _ _ q339 q342 (Money.flipEq _ _ q304) :); have q344 := (Money.payLe _ _ _ _ _ _ (@Money.payRight 1 _ q334 q341 q211
         (@Money.payLeft 1 _ q324 q333 q211 (@Money.payLeft 1 q220 q217 q301 q211 (Money.payLeaf 0 1 q211)))) (@Money.payNeg 1 _ _ q38 (@Money.payLeft 1 q337 q341 _ q38 q340)) (Money.weakenEq _ _ q306) :);
         have q355 := (Money.payLe _ _ _ _ _ _ (Money.payScale 8 1 q350 (q337 + q347) q2 q348) q354 (@Money.flipEq _ _ q307) :); have q356 := (Money.stepLL _ _ _ q343 (Money.stepLL _ _ _ q344 q355) :); have q357 := (Money.stepLL _ _ _
         (Money.stepLL _ _ _ q330 q331) q356 :); have q358 := (Money.payLt _ _ _ _ _ _ (@Money.payRight 1 _ _ q349 q209 (@Money.payRight 1 _ _ q346 q209 (@Money.payLeft 1 q214 q223 q353 q209 (Money.payLeaf 1 1 q209))))
         (@Money.payRight 1 _ _ q349 q211 (@Money.payLeft 1 q346 q324 _ q211 (@Money.payLeft 1 q220 q217 q301 q211 (Money.payLeaf 0 1 q211)))) q308 :); have q367 := (Money.stepTL _ _ _ q358 (Money.payLe _ _ _ _ _ _ q364 q366 q309) :);
         have q372 := (Money.payLt _ _ _ _ _ _ (@Money.payZero 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528576 _) q371 q310 :);
         have q387 := (fun (q312 : Money.scale 2 q21 < q41) => have q385 := (Money.stepTT _ _ _ (Money.payLt _ _ _ _ _ _ q375 q378 q312) (Money.payLt _ _ _ _ _ _ q381 q384 q311) :); have q386 := (Money.stepTT _ _ _ q367
         (Money.stepTT _ _ _ q372 q385) :); (Money.crash _ (Money.stepLT _ _ _ q357 q386) :) :); (Money.refuteLt _ _ q387 :)
       have q389 := Money.DB.mulScale 3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528575 0 q36
       have q390 := Money.DB.mulScale 0 115792089237316195423570985008687907853269984665640564039457584007913129639935 q2
       have q391 := Money.Translate.n_gap _ _ _ _ q158 (Money.NormLemma.rr q21) (@Money.Translate.yes _ _ (@Money.Translate.n_lt _ _ q266 q21 q158 (Money.NormLemma.rr q21)) (@And.right _ _ he))
       have q398 := fun (q11 : (¬Nat.cast (2 ^ 520 * Nat.card I) * -(q7 / q9) ≤ q3 :)) => have q256 := (Money.refuteLe _ _ (Money.Translate.no _ _ q255 q11) :); have q257 := (Money.protectCut _ q237 (Money.NormLemma.rr q209)
         (Money.NormLemma.rr q211) q256 :); have q258 := (Money.Bridge.cmpLt _ _ _ (Money.Bridge.right q38) _ _ _ (Money.Bridge.right q14) q207 q257 :); have q259 := (Money.payLt _ _ _ _ _ _ (@Money.payRight 2500 _ q183 _ q39 q176)
         (Money.payLeft _ _ _ q205 _ q204) q258 :); have q392 := (Money.protectCut _ q388 (Money.DB.mulScale 7 0 q2) (Money.NormLemma.rr q209) q389 (Money.NormLemma.rr q211) q390 q256 q391 (Money.DB.mulPP _ _ q173 q170)
         (Money.DB.floorB q41) :); have q393 := (Money.Bridge.cmpLe _ _ _ (Money.Bridge.right q41) _ (Money.scale 2 q21) _ q299 (Money.DB.Same.pos q264 q116) q392 :); have q394 := (Money.payLe _ _ _ _ _ _
         (Money.payRight _ _ _ q290 _ q288) q298 q393 :); have q395 := (Money.stepTL _ _ _ (Money.payLt _ _ _ _ _ _ q261 q263 q286) q394 :); have q396 := (Money.stepTT _ _ _ (Money.stepTT _ _ _ q192 q202) (Money.stepTT _ _ _ q259 q395) :);
         have q397 := (Money.stepLT _ _ _ (Money.stepLL _ _ _ q96 q139) (Money.stepLT _ _ _ q180 q396) :); (Money.crash _ q397 :)
       have q399 := Eq.mpr (id q8) (Eq.mpr (id q10) (Classical.byContradiction q398))
       have q400 := @id (Nat.cast (richSize I) * -x ≤ q3) (Eq.mpr (id q6) q399)
       have q401 := Eq.mpr (id (@congrArg _ Prop _ _ (fun _a => _a) q5)) q400
       exact Eq.mpr (id q4) q401)

lemma rich_exists : ∃ edges, @Rich I edges := by
  cases isEmpty_or_nonempty I
  · have z : Nat.card I = 0 := Nat.card_of_isEmpty
    have : richSize I = 0 := by simp [richSize]
    refine ⟨fun i => False.elim (by have := i.isLt; omega), ?_⟩
    intro a b ha
    have := pop_le a
    omega
  let bad (p : (I → Prop) × (I → Prop)) (edges : Fin (richSize I) → I × I) :=
    sparse I < pop p.1 ∧ sparse I < pop p.2 ∧
      ∀ e, ¬ (p.1 (edges e).1 ∧ p.2 (edges e).2)
  (suffices q0 : (prob fun (f : Fin (richSize I) → I × I) => ∃ (p : (I → Prop) × (I → Prop)), bad p f) < OfNat.ofNat (nat_lit 1) → ∃ (edges : Fin (richSize I) → I × I), Rich edges from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q1 := @Finite.of_fintype (Fin (richSize I)) (Fin.fintype (richSize I))
      have q3 := fun (q2 : Fin (richSize I)) => @Finite.instProd _ _ qi1 qi1
      have q5 := @Pi.finite _ _ qi1 (fun (q4 : I) => Prop.instFinite)
      have q7 := fun (q6 : (I → Prop) × (I → Prop)) => @prob_bad _ qi1 qi2 q6.1 q6.2
      have q8 := @prob_ex_le _ _ (@Pi.finite _ _ q1 q3) (@Finite.instProd _ _ q5 q5) _ _ q7
      have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
      let q10 : ℝ := Nat.cast (Nat.card I)
      have q11 := @congrArg _ Prop _ _ (fun _a => Nat.cast _a * rexp (-8 * q10) < 1) (Nat.card_prod (I → Prop) (I → Prop))
      have q12 := @congrArg _ Prop _ _ (fun _a => Nat.cast (_a * _a) * rexp (-8 * q10) < 1) (@Nat.card_fun _ Prop qi1)
      have q13 := @congrArg _ Prop _ _ (fun _a => _a = 2) (@Nat.card_eq_fintype_card Prop «Prop».fintype)
      have q14 := @congrArg _ Prop _ _ (fun _a => _a = 2) Fintype.card_prop
      have q15 := @congrArg _ Prop _ _ (fun _a => Nat.cast (_a ^ Nat.card I * _a ^ Nat.card I) * rexp (-8 * q10) < 1 :) (Eq.mpr (id q13) (Eq.mpr (id q14) rfl))
      let q17 := 2 ^ Nat.card I
      let q18 := Money.NormLemma.qp 7 0 * q10
      let q19 := log q18
      let q20 := -q18
      let q21 := log q20
      let q22 := Money.scale 5000 q21
      let q23 := Money.scale 5000 (log (Money.NormLemma.qp 7 0)) + q22
      have q24 := Money.payLeft _ _ _ q23 _ (Money.payLeaf 0 5000 q19)
      let q25 := log (Money.NormLemma.qp 1 0) * q10
      let q26 := log q25
      let q27 := Money.scale 5000 q26
      let q28 := log q10
      let q29 := q27 + Money.scale 5000 q28
      have q30 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 69325000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 5000 (log 1) + Money.scale 5000 (log (log (Money.NormLemma.qp 1 0))))) _ (Money.payRight _ _ _ q29 _ q24)
      let q31 := Money.scale 10000 q21
      have q32 := Money.payRight 5000 q22 q31 (Money.scale 5000 (log (Money.NormLemma.qp 7 0))) q21 (Money.payLeaf 5000 5000 q21)
      let q33 := Money.scale 0 q19
      have q34 := Money.payRight _ _ _ q29 _ (Money.payRight _ _ _ q33 _ q32)
      have q35 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 69325000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 5000 (log 1) + Money.scale 5000 (log (log (Money.NormLemma.qp 1 0))))) _ q34
      have q36 := Money.payLe _ _ _ _ _ _ q30 q35 (Money.flipEq _ _ (log_neg_eq_log q18))
      have q37 := Money.payLeaf 69310000 15000 (log (Money.NormLemma.qp 1 0))
      have q38 := Money.payRight _ _ _ (Money.scale 48045692 1) _ q37
      have q39 := Money.payLeft _ _ _ (Money.scale 0 (log 1) + Money.scale 5000 (log (log (Money.NormLemma.qp 1 0)))) _ q38
      let q40 := Money.scale 5000 (log (Money.NormLemma.qp 7 0)) + q31
      let q41 := q29 + (q33 + q40)
      have q42 := Money.payScale 5000 3 (Money.scale 48045692 1 + Money.scale 69310000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 0 (log 1) + Money.scale 5000 (log (log (Money.NormLemma.qp 1 0)))) + q41)
        (Money.scale 48045692 1 + Money.scale 69325000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 0 (log 1) + Money.scale 5000 (log (log (Money.NormLemma.qp 1 0)))) + q41) (log (Money.NormLemma.qp 1 0)) (Money.payLeft _ _ _ q41 _ q39)
      have q43 := Money.payLeft _ _ _ (Money.scale 5000 (log (log (Money.NormLemma.qp 1 0)))) _ (Money.payLeaf 0 5000 (log 1))
      have q44 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 69325000 (log (Money.NormLemma.qp 1 0))) _ q43
      have q45 := Money.payPlus _ _ _ _ _ _ q42 (Money.payLeft _ _ _ q41 _ q44)
      have q46 := Money.payLeaf 5000 5000 (log (Money.NormLemma.qp 7 0))
      let q47 := Money.scale 10000 (log (Money.NormLemma.qp 7 0)) + q31
      have q48 := Money.payRight 5000 q40 q47 q33 (log (Money.NormLemma.qp 7 0)) (Money.payLeft _ _ _ q31 _ q46)
      have q49 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 69310000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 0 (log 1) + Money.scale 5000 (log (log (Money.NormLemma.qp 1 0))))) _ (Money.payRight _ _ _ q29 _ q48)
      have q50 := Money.payLe _ _ _ _ _ _ q45 q49 (@Money.flipEq _ _ (@Money.LogConst.splitLog 7 1 3 0 rfl))
      have q51 := Money.payRight _ _ _ q27 _ (Money.payLeaf 0 5000 q28)
      have q52 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 69310000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 0 (log 1) + Money.scale 5000 (log (log (Money.NormLemma.qp 1 0))))) _ (Money.payLeft _ _ _
        (q33 + q47) _ q51)
      have q53 := Money.payPlus _ _ _ _ _ _ (@Money.payRight 5000 _ _ _ _ (@Money.payRight 5000 _ _ _ _ q48)) q52
      have q54 := Money.Translate.n_lt _ _ _ _ Money.Translate.nzero (Money.NormLemma.rr q10)
      have q55 := Money.Translate.yes _ _ q54 (@Nat.card_pos _ qi2 qi1)
      have q56 := Money.DB.Same.pos (Money.DB.scaleSame 7 0 q10) q55
      have q57 := Money.payLe _ _ _ _ _ _ q53 (@Money.payRight 5000 _ _ _ q19 (@Money.payRight 5000 _ _ _ q19 (@Money.payLeft 5000 q33 _ q40 q19 (Money.payLeaf 0 5000 q19)))) (Money.flipEq _ _ (Money.DB.mulLogP _ _ q56))
      let q58 := Money.scale 0 q26
      have q59 := Money.payLeft 5000 q58 q27 (Money.scale 0 q28) q26 (Money.payLeaf 0 5000 q26)
      let q60 := Money.scale 5000 q19
      let q61 := q60 + q40
      have q62 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 69310000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 0 (log 1) + Money.scale 5000 (log (log (Money.NormLemma.qp 1 0))))) _ (Money.payLeft _ _ _ q61 _ q59)
      have q63 := Money.payLeaf 5000 5000 (log (log (Money.NormLemma.qp 1 0)))
      have q64 := Money.payRight _ _ _ (Money.scale 0 (log 1)) _ q63
      have q65 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 69310000 (log (Money.NormLemma.qp 1 0))) _ q64
      have q66 := Money.payLeft _ _ _ (q58 + Money.scale 0 q28 + q61) _ q65
      have q67 := Money.payPlus _ _ _ _ _ _ q66 (@Money.payRight 5000 _ _ _ q28 (@Money.payLeft 5000 _ _ q61 q28 (@Money.payRight 5000 _ _ q58 q28 (Money.payLeaf 0 5000 q28))))
      have q75 := fun (q68 : Money.scale 6931 1 < Money.scale 10000 (log (Money.NormLemma.qp 1 0))) (q69 : Money.scale 10000 (log (Money.NormLemma.qp 1 0)) < Money.scale 6932 1) => have q71 := (Money.payLt _ _ _ _ _ _
        (@Money.payScale 6932 6931 _ _ _ (@Money.payLeft 48045692 _ _ _ _ (@Money.payLeaf 0 48045692 _))) (@Money.payScale 6932 10000 _ _ _ (@Money.payRight 69320000 _ _ _ _ (@Money.payLeaf 69320000 69320000 _))) q68 :);
        have q72 := (Money.payLt _ _ _ _ _ _ (@Money.payScale 6931 10000 _ _ _ (@Money.payRight 69310000 _ _ _ _ (@Money.payLeaf 69330000 69310000 _))) (@Money.payScale 6931 6932 _ _ _ (@Money.payLeft 48045692 _ _ _ _
        (@Money.payLeaf 0 48045692 _))) q69 :); have q74 := (fun (q70 : log (Money.NormLemma.qp 1 0) ≤ 0) => have q73 := (Money.stepTL _ _ _ q72 (@Money.payLe 10000 _ _ _ _ _ (@Money.payRight 10000 _ _ _ _ (@Money.payLeaf 69320000 10000 _))
        (@Money.payZero 10000 _) q70) :); (Money.crash _ (Money.stepTT _ _ _ q71 q73) :) :); (Money.refuteLe _ _ q74 :)
      have q76 := Money.protectCut _ q75 Money.LogConst.lower Money.LogConst.upper
      have q77 := Money.DB.mulLogP _ _ (Money.DB.mulPP _ _ q76 q55)
      have q78 := Money.payLe _ _ _ _ _ _ q62 q67 (Money.weakenEq _ _ q77)
      have q79 := Money.stepLL _ _ _ (Money.stepLL _ _ _ q36 q50) (Money.stepLL _ _ _ q57 q78)
      have q80 := Money.payLeft _ _ _ (Money.scale 69310000 (log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 0 48045692 1)
      have q81 := Money.payLeft _ _ _ (Money.scale 0 (log 1) + Money.scale 10000 (log (log (Money.NormLemma.qp 1 0)))) _ q80
      let q82 := q58 + Money.scale 5000 q28
      let q83 := q82 + q61
      let q84 := Money.scale 0 1 + Money.scale 69310000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 0 (log 1) + Money.scale 10000 (log (log (Money.NormLemma.qp 1 0)))) + q83
      have q85 := Money.payScale 6932 6931 q84 (Money.scale 48045692 1 + Money.scale 69310000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 0 (log 1) + Money.scale 10000 (log (log (Money.NormLemma.qp 1 0)))) + q83) 1
        (Money.payLeft _ _ _ q83 _ q81)
      have q86 := Money.payLeaf 69310000 69320000 (log (Money.NormLemma.qp 1 0))
      have q87 := Money.payLeft _ _ _ (Money.scale 0 (log 1) + Money.scale 10000 (log (log (Money.NormLemma.qp 1 0)))) _ (Money.payRight _ _ _ (Money.scale 0 1) _ q86)
      let q88 := Money.scale 0 1 + Money.scale 138630000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 0 (log 1) + Money.scale 10000 (log (log (Money.NormLemma.qp 1 0)))) + q83
      have q89 := Money.payScale 6932 10000 q84 q88 (log (Money.NormLemma.qp 1 0)) (Money.payLeft _ _ _ q83 _ q87)
      have q90 := Money.payLt _ _ _ _ _ _ q85 q89 Money.LogConst.lower
      have q91 := Money.payLeaf 69320000 69310000 (log (Money.NormLemma.qp 1 0))
      have q92 := Money.payLeft _ _ _ (Money.scale 0 (log 1) + Money.scale 10000 (log (log (Money.NormLemma.qp 1 0)))) _ (Money.payRight _ _ _ (Money.scale 0 1) _ q91)
      let q93 := Money.scale 0 1 + Money.scale 69320000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 0 (log 1) + Money.scale 10000 (log (log (Money.NormLemma.qp 1 0)))) + q83
      have q94 := Money.payScale 6931 10000 q93 q88 (log (Money.NormLemma.qp 1 0)) (Money.payLeft _ _ _ q83 _ q92)
      have q95 := Money.payScale 6931 6932 q93 (Money.scale 48045692 1 + Money.scale 69320000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 0 (log 1) + Money.scale 10000 (log (log (Money.NormLemma.qp 1 0)))) + q83) 1
        (@Money.payLeft 48045692 _ _ q83 _ (@Money.payLeft 48045692 _ _ _ _ (@Money.payLeft 48045692 _ _ _ _ (Money.payLeaf 0 48045692 1))))
      have q96 := Money.payLt _ _ _ _ _ _ q94 q95 Money.LogConst.upper
      have q97 := Money.Bridge.right (log (Money.NormLemma.qp 1 0))
      have q105 := fun (q98 : Money.scale 6931 1 < Money.scale 10000 (log (Money.NormLemma.qp 1 0))) (q99 : Money.scale 10000 (log (Money.NormLemma.qp 1 0)) < Money.scale 6932 1) => have q101 := (Money.payLt _ _ _ _ _ _
        (@Money.payScale 3068 6931 _ _ _ (@Money.payLeft 21264308 _ _ _ _ (@Money.payLeaf 10000 21264308 _))) (@Money.payScale 3068 10000 _ _ _ (@Money.payRight 30680000 _ _ _ _ (@Money.payLeaf 30690000 30680000 _))) q98 :);
        have q102 := (Money.payLt _ _ _ _ _ _ (@Money.payScale 3069 10000 _ _ _ (@Money.payRight 30690000 _ _ _ _ (@Money.payLeaf 30680000 30690000 _))) (@Money.payScale 3069 6932 _ _ _ (@Money.payLeft 21274308 _ _ _ _
        (@Money.payLeaf 10000 21274308 _))) q99 :); have q104 := (fun (q100 : 1 ≤ log (Money.NormLemma.qp 1 0)) => have q103 := (Money.stepTL _ _ _ q102 (@Money.payLe 10000 _ _ _ _ _ (@Money.payLeft 10000 _ _ _ _
        (@Money.payLeaf 21274308 10000 _)) (@Money.payRight 10000 _ _ _ _ (@Money.payLeaf 30680000 10000 _)) q100) :); (Money.crash _ (Money.stepTT _ _ _ q101 q103) :) :); (Money.refuteLe _ _ q104 :)
      have q106 := Money.protectCut _ q105 Money.LogConst.lower Money.LogConst.upper
      have q107 := Money.Bridge.cmpLt _ _ _ q97 _ _ _ (Money.Bridge.right 1) q76 q106
      have q108 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 69320000 (log (Money.NormLemma.qp 1 0))) _ q64
      have q109 := Money.payRight _ _ _ (Money.scale 48045692 1 + Money.scale 69320000 (log (Money.NormLemma.qp 1 0))) _ q43
      have q110 := Money.payLt _ _ _ _ _ _ (Money.payLeft _ _ _ q83 _ q108) (Money.payLeft _ _ _ q83 _ q109) q107
      have q111 := Money.payLeaf 69320000 5000 (log (Money.NormLemma.qp 1 0))
      have q112 := Money.payRight _ _ _ (Money.scale 48045692 1) _ q111
      have q113 := Money.payLeft _ _ _ (Money.scale 5000 (log 1) + Money.scale 5000 (log (log (Money.NormLemma.qp 1 0)))) _ q112
      let q114 := q82 + (q60 + q23)
      have q115 := Money.payScale 5000 1 (Money.scale 48045692 1 + Money.scale 69320000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 5000 (log 1) + Money.scale 5000 (log (log (Money.NormLemma.qp 1 0)))) + q114)
        (Money.scale 48045692 1 + Money.scale 69325000 (log (Money.NormLemma.qp 1 0)) + (Money.scale 5000 (log 1) + Money.scale 5000 (log (log (Money.NormLemma.qp 1 0)))) + q114) (log (Money.NormLemma.qp 1 0))
        (Money.payLeft _ _ _ q114 _ q113)
      have q116 := Money.payPlus _ _ _ _ _ _ q115 (@Money.payRight 5000 q114 _ _ q26 (@Money.payLeft 5000 q82 q29 _ q26 (@Money.payLeft 5000 q58 q27 _ q26 (Money.payLeaf 0 5000 q26))))
      let q118 := rexp q20
      let q119 := log q118
      let q122 := Money.NormLemma.qp 1 0 ^ q10
      let q123 := q122 * q122
      let q124 := q118 * q123
      let q125 := log q124
      let q126 := log q123
      let q128 := log q122
      let q132 := Money.scale 2 q25
      let q133 := Money.scale 1 q125
      have q134 := Money.payLeft _ _ _ q133 _ (Money.payLeaf 0 1 q119)
      let q135 := Money.scale 2 q128
      let q136 := Money.scale 1 q126
      let q137 := q135 + q136
      let q138 := q132 + Money.scale 1 (log 1)
      have q139 := Money.payRight _ _ _ (Money.scale 1 q20 + q138) _ (Money.payRight _ _ _ q137 _ q134)
      have q141 := Money.payRight _ _ _ q132 _ (Money.payLeaf 1 1 (log 1))
      let q142 := Money.scale 2 q20
      let q143 := Money.scale 0 q119
      have q144 := Money.payLeft _ _ _ (q137 + (q143 + q133)) _ (Money.payRight _ _ _ q142 _ q141)
      have q146 := Money.payRight _ _ _ q143 _ (Money.payLeaf 0 1 q125)
      let q147 := q142 + (q132 + Money.scale 2 (log 1))
      have q148 := Money.payRight _ _ _ q147 _ (Money.payRight _ _ _ q137 _ q146)
      have q149 := Money.payRight _ _ _ q135 _ (Money.payLeaf 1 1 q126)
      let q150 := Money.scale 1 q119
      let q151 := q150 + Money.scale 0 q125
      have q152 := Money.payRight _ _ _ q147 _ (Money.payLeft _ _ _ q151 _ q149)
      have q153 := Money.payPlus _ _ _ _ _ _ (@Money.payRight 1 _ _ q147 q119 (@Money.payRight 1 _ _ q137 q119 (@Money.payLeft 1 q143 _ _ q119 (Money.payLeaf 0 1 q119)))) q152
      let q156 := Money.scale 2 q126
      have q157 := Money.payLeft _ _ _ q156 _ (Money.payLeaf 0 2 q128)
      have q158 := Money.payRight _ _ _ q147 _ (Money.payLeft _ _ _ q151 _ q157)
      have q159 := Money.payLeft _ _ _ (Money.scale 2 (log 1)) _ (Money.payLeaf 2 2 q25)
      have q160 := Money.payLeft _ _ _ (Money.scale 0 q128 + q156 + q151) _ (Money.payRight _ _ _ q142 _ q159)
      have q162 := Money.payLeft _ _ _ q136 _ (Money.payLeaf 0 1 q128)
      let q163 := Money.scale 4 q25
      let q164 := q142 + (q163 + Money.scale 2 (log 1))
      have q165 := Money.payRight _ _ _ q164 _ (Money.payLeft _ _ _ q151 _ q162)
      have q166 := Money.payRight _ _ _ q164 _ (@Money.payLeft 1 _ q137 q151 q128 (@Money.payLeft 1 _ q135 q136 q128 (@Money.payLeaf 1 1 q128)))
      let q169 := q137 + (q150 + q133)
      let q170 := q142 + (q163 + Money.scale 1 (log 1))
      have q171 := Money.payScale 1 2 (q142 + q138 + q169) (q170 + q169) q25 (@Money.payLeft 2 _ _ _ q25 (@Money.payRight 2 q138 _ q142 q25 (@Money.payLeft 2 q132 q163 _ q25 (Money.payLeaf 2 2 q25))))
      have q172 := Money.payNeg _ _ _ _ (@Money.payLeft 1 _ _ q169 q20 (@Money.payLeft 1 _ q142 q138 q20 (@Money.payLeaf 1 1 q20)))
      have q176 := fun (q117 : q119 = q20) (q120 : log 1 = 0) (q121 : q125 = q119 + q126) (q127 : q128 = q25) (q129 : q126 = q128 + q128) (q130 : log 1 ≤ q125) => have q140 := (Money.payLe _ _ _ _ _ _ q139 (@Money.payLeft 1 _ _ _ q20
        (@Money.payLeft 1 _ _ q138 q20 (@Money.payLeaf 1 1 q20))) (Money.weakenEq _ _ q117) :); have q145 := (Money.payLe _ _ _ _ _ _ (@Money.payZero 1 _) q144 (Money.flipEq _ _ q120) :); have q154 := (Money.payLe _ _ _ _ _ _ q148 q153
        (@Money.weakenEq q125 _ q121) :); have q155 := (Money.stepLL _ _ _ q140 (Money.stepLL _ _ _ q145 q154) :); have q161 := (Money.payLe _ _ _ _ _ _ q158 q160 (Money.weakenEq _ _ q127) :); have q167 := (Money.payLe _ _ _ _ _ _
        (@Money.payRight 1 _ _ _ q126 (@Money.payLeft 1 _ _ q151 q126 (@Money.payRight 1 q136 q156 _ q126 (Money.payLeaf 1 1 q126)))) (Money.payPlus _ _ _ _ _ _ q165 q166) (@Money.weakenEq q126 _ q129) :);
        have q168 := (Money.payLe _ _ _ _ _ _ (@Money.payLeft 1 _ q164 _ _ (@Money.payRight 1 _ _ q142 _ (@Money.payRight 1 _ _ q163 _ (Money.payLeaf 1 1 (log 1))))) (@Money.payRight 1 _ _ _ q125 (@Money.payRight 1 q151 _ q137 q125
        (@Money.payRight 1 _ q133 q150 q125 (Money.payLeaf 0 1 q125)))) q130 :); have q175 := (fun (q131 : q132 < -q20) => have q173 := (Money.stepLT _ _ _ q168 (Money.payLt _ _ _ _ _ _ q171 q172 q131) :); have q174 := (Money.stepLT _ _ _
        (Money.stepLL _ _ _ q161 q167) q173 :); (Money.crash _ (Money.stepLT _ _ _ q155 q174) :) :); (Money.refuteLt _ _ q175 :)
      have q177 := Money.NormLemma.co₂ HPow.hPow _ _ _ _ (Money.NormLemma.qp_nat 1) (Money.NormLemma.rr q10)
      have q178 := Money.NormLemma.tr _ _ _ (Money.Translate.rpowN (Nat.cast 2) (Nat.card I)) q177
      have q179 := Money.NormLemma.tr _ _ _ (Money.Translate.npow 2 (Nat.card I)) q178
      have q180 := Money.NormLemma.tr _ _ _ (Money.Translate.nmul q17 q17) (Money.NormLemma.co₂ HMul.hMul _ _ _ _ q179 q179)
      have q181 := Money.NormLemma.co Neg.neg _ _ (Money.NormLemma.qp_nat 7)
      have q182 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ q181 (Money.NormLemma.rr q10)
      have q183 := Money.NormLemma.tineg (Money.NormLemma.qp 7 0) q10
      have q184 := Money.NormLemma.co rexp _ _ (Money.NormLemma.tr _ _ _ q182 q183)
      have q185 := Money.NormLemma.tr _ _ _ (Money.NormLemma.co₂ HMul.hMul _ _ _ _ q180 q184) (Money.NormLemma.ticomm q123 q118)
      have q186 := Money.Translate.r_lt _ _ _ _ q185 (Money.NormLemma.rr 1)
      have q189 := Money.NormLemma.ticomm q10 (log (Money.NormLemma.qp 1 0))
      have q190 := Money.DB.rpLog _ _ _ q189 (Money.relax _ _ (Money.NormLemma.qp_pos 1 0))
      have q196 := fun (q191 : 0 < q124) (q192 : 0 ≤ q118) => have q195 := (fun (q193 : q123 ≤ 0) => Money.absurdLe _ _ (Money.DB.mulNB _ _ q192 q193) q191 :); (Money.refuteLe _ _ q195 :)
      have q202 := fun (q16 : ¬Nat.cast (q17 * q17) * rexp (-8 * q10) < 1) => have q187 := (Money.refuteLt _ _ (Money.Translate.no _ _ q186 q16) :); have q188 := (Money.DB.mulLogP _ _ (Money.stepTL _ _ _ Money.DB.onePos q187) :);
        have q197 := (Money.protectCut _ q196 (Money.stepTL _ _ _ Money.DB.onePos q187) (Money.relax _ _ (exp_pos q20)) :); have q198 := (Money.protectCut _ q176 (log_exp q20) log_one q188 q190 (Money.DB.mulLogP _ _ q197)
        (Money.DB.logPosLe _ _ Money.DB.onePos q187) :); have q199 := (Money.Bridge.cmpLe _ _ _ (Money.Bridge.left q20) _ q132 _ (@Money.Bridge.dyadic _ q25 q26 (@Money.Bridge.right q25) 1) (Money.DB.negGt _ q56) q198 :);
        have q200 := (Money.payLe _ _ _ _ _ _ (@Money.payRight 5000 _ q83 _ q21 (@Money.payRight 5000 _ q61 q82 q21 (@Money.payRight 5000 q23 q40 q60 q21 q32))) q116 q199 :); have q201 := (Money.stepTT _ _ _ (Money.stepTT _ _ _ q90 q96)
        (Money.stepTL _ _ _ q110 q200) :); (Money.crash _ (Money.stepLT _ _ _ q79 q201) :)
      have q203 := Eq.mpr (id q12) (Eq.mpr (id q15) (Classical.byContradiction q202))
      exact q0 (lt_of_le_of_lt q8 (Eq.mpr (id q11) q203))); intro this)
  obtain ⟨f, hf⟩ := prob_lt this
  refine ⟨f, fun a b ha hb => ?_⟩
  by_contra h
  exact hf ⟨(a, b), ha, hb, not_exists.mp h⟩

end Rich

/-- Length for recursive child. -/
def children (I : Type) := Nat.card I / 2 ^ 100

/-- Degree-16 fan into shorter row; sparse neighborhoods almost
16 times as big. -/
def Fan (f : (I × Fin 16) → J) : Prop :=
  ∀ a : I → Prop, pop a ≤ sparse I →
    13 * pop a ≤ pop (hits f (fun e => a e.1))

/-- Bad event for size `s+1`: images trapped in a small mask. -/
private def dimBad (s : Fin (sparse I)) (f : (I × Fin 16) → J) :=
  ∃ p : {a : I → Prop // pop a = s.val + 1} × {b : J → Prop // pop b ≤ 13 * (s.val + 1)},
    ∀ e, p.1.val e.1 → p.2.val (f e)

/-- Source mask count × target mask count × trapping probability. -/
private lemma sparse_rate (n m k : ℕ) (hm : m = n / 2 ^ 100)
    (hk : 0 < k) (le : k ≤ n / 2 ^ 256) :
    ((4 * n / k : ℝ) ^ k * ((4 * m : ℝ) / (13 * k)) ^ (13 * k)) *
      ((13 * k : ℝ) / m) ^ (k * 16) ≤ (1 / 2) ^ k := by
  rw [mul_comm k 16, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 11)
   let q4 : ℝ := 13 * Nat.cast k
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 := Real.log (Nat.cast m)⁻¹
   let q7 := Real.log (Nat.cast m)
   have q8 := Money.payLeft _ _ _ (Money.scale 327680000 q7) _ (Money.payLeaf 0 327680000 q6)
   let q9 : ℝ := (Nat.cast m)⁻¹ * Nat.cast k
   let q10 := Real.log q9
   let q11 := Money.scale 327680000 q10
   let q12 := Real.log (Nat.cast k)
   let q13 := q11 + Money.scale 327680000 q12
   have q14 := Money.payRight _ _ _ (Money.scale 16619148999876 1 + (Money.scale 23985022690000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1))) _ (Money.payLeft _ _ _ q13 _ q8)
   let q15 := Money.NormLemma.qp 12 0 * q9
   let q16 := Real.log q15
   let q17 := Money.scale 327680000 q16
   let q18 := q15 ^ 16
   let q19 := Real.log q18
   let q20 := Money.scale 20480000 q19
   let q21 := Money.NormLemma.qp 12 0 * Nat.cast k
   let q22 := Real.log q21
   let q23 := Money.scale 266240000 q22
   let q24 := q21⁻¹
   let q25 := Real.log q24
   let q26 := q24 * Nat.cast m
   let q27 := Real.log q26
   let q28 := Money.scale 266240000 q27
   let q29 := Money.NormLemma.qp 3 0 * q26
   let q30 := Real.log q29
   let q31 := Money.scale 266240000 q30
   let q32 := q28 + q31
   let q33 := q23 + Money.scale 266240000 q25 + q32
   let q34 := q17 + (Money.scale 327680000 (Real.log (Money.NormLemma.qp 12 0)) + q20) + q33
   let q35 := q29 ^ 13
   let q36 := Real.log q35
   let q37 := Money.scale 20480000 q36
   let q38 := Real.log (Nat.cast k)⁻¹
   let q39 := Money.scale 20480000 q38
   let q40 := Money.scale 286720000 (Real.log (Money.NormLemma.qp 3 0)) + (q37 + q39)
   let q41 : ℝ := (Nat.cast k)⁻¹ * Nat.cast n
   let q42 := Money.scale 20480000 (Real.log q41)
   let q43 := q42 + Money.scale 61440000 (Real.log (Nat.cast n))
   let q44 := q35 * q41
   let q45 := Money.scale 20480000 (Real.log q44)
   let q46 := q18 * q44
   let q47 := Real.log q46
   let q48 := q45 + Money.scale 20480000 q47
   let q49 := q43 + q48
   let q50 := q40 + q49
   let q51 := Money.NormLemma.qp 3 0 * q46
   let q52 := Real.log q51
   let q53 := Money.scale 20480000 q52
   let q54 := Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935 * Nat.cast n
   let q55 := Real.log q54
   let q56 := Money.scale 40960000 q55
   let q57 := q53 + q56
   let q58 := Money.NormLemma.qp 0 1267650600228229401496703205375 * Nat.cast n
   let q59 := Real.log q58
   let q60 := Money.scale 61440000 q59
   let q61 := Money.scale 40960000 (Real.log (Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935)) + q60
   let q62 := q57 + q61 + (Money.scale 61440000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 20480000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 40960000 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0))))
   let q63 := q50 + q62
   have q64 := Money.payLeft _ _ _ q63 _ (Money.payLeft _ _ _ q34 _ q14)
   let q65 := Money.scale 0 q6
   have q66 := Money.payRight _ _ _ q65 _ (Money.payLeaf 0 327680000 q7)
   have q67 := Money.payRight _ _ _ (Money.scale 16619148999876 1 + (Money.scale 23985022690000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1))) _ (Money.payLeft _ _ _ q13 _ q66)
   have q68 := Money.payLeft _ _ _ q63 _ (Money.payLeft _ _ _ q34 _ q67)
   have q69 := Money.payLe _ _ _ _ _ _ q64 (Money.payNeg _ _ _ _ q68) (Money.weakenEq _ _ (Real.log_inv (Nat.cast m)))
   have q70 := Money.payRight _ _ _ (Money.scale 327680000 (Real.log (Money.NormLemma.qp 12 0))) _ (Money.payLeaf 0 20480000 q19)
   have q71 := Money.payLeft _ _ _ q33 _ (Money.payRight _ _ _ q17 _ q70)
   let q72 := q65 + Money.scale 0 q7
   let q73 := Money.scale 16619148999876 1 + (Money.scale 23985022690000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1)) + (q72 + q13)
   have q74 := Money.payLeft _ _ _ q63 _ (Money.payRight _ _ _ q73 _ q71)
   let q75 := Money.scale 0 q19
   let q76 := Money.scale 327680000 (Real.log (Money.NormLemma.qp 12 0)) + q75
   have q77 := Money.payLeft _ _ _ q76 _ (Money.payLeaf 327680000 327680000 q16)
   have q78 := Money.payRight _ _ _ q73 _ (Money.payLeft _ _ _ q33 _ q77)
   let q79 := Money.scale 655360000 q16
   let q80 := q79 + q76
   have q81 := Money.payScale 20480000 16 (q73 + (q17 + q76 + q33) + q63) (q73 + (q80 + q33) + q63) q16 (Money.payLeft _ _ _ q63 _ q78)
   have q82 := Money.payLe _ _ _ _ _ _ q74 q81 (@Money.weakenEq q19 _ (@Money.DB.powLog q15 16))
   have q83 := Money.payRight _ _ _ q23 _ (Money.payLeaf 0 266240000 q25)
   have q84 := Money.payRight _ _ _ q80 _ (Money.payLeft _ _ _ q32 _ q83)
   have q85 := Money.payLeft _ _ _ q63 _ (Money.payRight _ _ _ q73 _ q84)
   let q86 := Money.scale 0 q25
   have q87 := Money.payLeft _ _ _ q86 _ (Money.payLeaf 0 266240000 q22)
   have q88 := Money.payRight _ _ _ q80 _ (Money.payLeft _ _ _ q32 _ q87)
   have q89 := Money.payLeft _ _ _ q63 _ (Money.payRight _ _ _ q73 _ q88)
   have q90 := Money.payLe _ _ _ _ _ _ q85 (Money.payNeg _ _ _ _ q89) (Money.weakenEq _ _ (Real.log_inv q21))
   have q91 := Money.stepLL _ _ _ q69 (Money.stepLL _ _ _ q82 q90)
   have q92 := Money.payLeft _ _ _ q39 _ (Money.payLeaf 0 20480000 q36)
   have q93 := Money.payRight _ _ _ (Money.scale 286720000 (Real.log (Money.NormLemma.qp 3 0))) _ q92
   have q94 := Money.payLeft _ _ _ q62 _ (Money.payLeft _ _ _ q49 _ q93)
   let q95 := Money.scale 0 q22 + q86
   let q96 := q73 + (q80 + (q95 + q32))
   have q97 := Money.payRight _ _ _ q80 _ (@Money.payRight 266240000 q32 _ q95 q30 (@Money.payRight 266240000 q31 _ q28 q30 (@Money.payLeaf 266240000 266240000 q30)))
   let q98 := Money.scale 0 q36
   let q99 := Money.scale 286720000 (Real.log (Money.NormLemma.qp 3 0)) + (q98 + q39) + q49 + q62
   have q100 := Money.payLeft _ _ _ q99 _ (Money.payRight _ _ _ q73 _ q97)
   let q101 := q28 + Money.scale 532480000 q30
   let q102 := q95 + q101
   let q103 := q80 + q102
   let q104 := q73 + q103
   have q105 := Money.payScale 20480000 13 (q96 + q99) (q104 + q99) q30 q100
   have q106 := Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ q96 _ q94) q105 (@Money.weakenEq q36 _ (@Money.DB.powLog q29 13))
   have q107 := Money.payRight _ _ _ q98 _ (Money.payLeaf 0 20480000 q38)
   have q108 := Money.payRight _ _ _ (Money.scale 286720000 (Real.log (Money.NormLemma.qp 3 0))) _ q107
   have q109 := Money.payLeft _ _ _ q62 _ (Money.payLeft _ _ _ q49 _ q108)
   have q110 := Money.payRight _ _ _ (Money.scale 16619148999876 1 + (Money.scale 23985022690000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1))) _ (@Money.payRight 20480000 _ q13 q72 q12
     (@Money.payRight 20480000 _ _ q11 q12 (@Money.payLeaf 307200000 20480000 q12)))
   let q111 := q98 + Money.scale 0 q38
   let q112 := Money.scale 286720000 (Real.log (Money.NormLemma.qp 3 0)) + q111 + q49
   let q113 := q112 + q62
   have q114 := Money.payLeft _ _ _ q113 _ (Money.payLeft _ _ _ q103 _ q110)
   have q115 := Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ q104 _ q109) (Money.payNeg _ _ _ _ q114) (Money.weakenEq _ _ (Real.log_inv (Nat.cast k)))
   have q116 := Money.payRight _ _ _ (Money.scale 23985022690000 (Real.log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 122880000 266240000 (Real.log 1))
   have q117 := Money.payRight _ _ _ (Money.scale 16619148999876 1) _ q116
   let q118 := q72 + (q11 + Money.scale 307200000 q12)
   have q119 := Money.payLeft _ _ _ q103 _ (Money.payLeft _ _ _ q118 _ q117)
   have q120 := Money.payLe _ _ _ _ _ _ (Money.payLeft _ _ _ q113 _ q119) (@Money.payZero 266240000 _) (Money.weakenEq _ _ Real.log_one)
   have q121 := Money.payLeft _ _ _ (Money.scale 61440000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 20480000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 40960000 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0)))) _ (@Money.payRight 40960000 _ q61 q57 _
     (@Money.payLeft 40960000 _ _ q60 _ (@Money.payLeaf 0 40960000 _)))
   have q122 := Money.payRight _ _ _ (Money.scale 16619148999876 1 + (Money.scale 23985022690000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 122880000 (Real.log 1)) + q118 + q103) _ (Money.payRight _ _ _ q112 _ q121)
   have q123 := Money.payRight _ _ _ (Money.scale 23985022690000 (Real.log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 122880000 40960000 (Real.log 1))
   have q124 := Money.payRight _ _ _ (Money.scale 16619148999876 1) _ q123
   have q125 := Money.payLeft _ _ _ q103 _ (Money.payLeft _ _ _ q118 _ q124)
   let q126 := Money.scale 0 (Real.log (Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935)) + q60
   let q127 := q57 + q126
   have q128 := Money.payLeft _ _ _ (q112 + (q127 + (Money.scale 61440000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 20480000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 40960000 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0)))))) _ q125
   have q129 := Money.payLeaf 0 40960000 (Real.log (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0))
   have q130 := Money.payLeft _ _ _ (Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0))) _ q129
   have q131 := Money.payRight _ _ _ (Money.scale 61440000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 20480000 (Real.log (Money.NormLemma.qp 0 1))) _ q130
   have q132 := Money.payRight _ _ _ q112 _ (Money.payRight _ _ _ q127 _ q131)
   let q133 := Money.scale 16619148999876 1 + (Money.scale 23985022690000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 163840000 (Real.log 1)) + q118 + q103
   have q134 := Money.payNeg _ _ _ _ (Money.payRight _ _ _ q133 _ q132)
   have q135 := Money.payLe _ _ _ _ _ _ q122 (Money.payPlus _ _ _ _ _ _ q128 q134) (@Money.weakenEq _ _ (@Money.LogConst.ratLog 0 115792089237316195423570985008687907853269984665640564039457584007913129639935))
   have q136 := Money.stepLL _ _ _ (Money.stepLL _ _ _ q106 q115) (Money.stepLL _ _ _ q120 q135)
   have q137 := Money.payRight _ _ _ (Money.scale 23985022690000 (Real.log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 102400000 61440000 (Real.log 1))
   have q138 := Money.payRight _ _ _ (Money.scale 16619148999876 1) _ q137
   have q139 := Money.payLeft _ _ _ q103 _ (Money.payLeft _ _ _ q118 _ q138)
   have q140 := Money.payLeft _ _ _ (q112 + (q127 + (Money.scale 61440000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 20480000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 0 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 122880000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0)))))) _ q139
   have q141 := Money.payLeaf 61440000 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0))
   have q142 := Money.payRight _ _ _ (Money.scale 0 (Real.log (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0))) _ q141
   have q143 := Money.payRight _ _ _ (Money.scale 61440000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 20480000 (Real.log (Money.NormLemma.qp 0 1))) _ q142
   have q144 := Money.payRight _ _ _ q112 _ (Money.payRight _ _ _ q127 _ q143)
   have q145 := Money.payNeg _ _ _ _ (Money.payRight _ _ _ q133 _ q144)
   have q146 := Money.payLeaf 61440000 61440000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375))
   have q147 := Money.payLeft _ _ _ (Money.scale 20480000 (Real.log (Money.NormLemma.qp 0 1))) _ q146
   have q148 := Money.payLeft _ _ _ (Money.scale 0 (Real.log (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 122880000 (Real.log
     (Money.NormLemma.qp 1267650600228229401496703205375 0))) _ q147
   have q149 := Money.payRight _ _ _ q112 _ (Money.payRight _ _ _ q127 _ q148)
   have q150 := Money.payRight _ _ _ (Money.scale 16619148999876 1 + (Money.scale 23985022690000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 102400000 (Real.log 1)) + q118 + q103) _ q149
   have q151 := Money.payLe _ _ _ _ _ _ (Money.payPlus _ _ _ _ _ _ q140 q145) q150 (@Money.flipEq _ _ (@Money.LogConst.ratLog 0 1267650600228229401496703205375))
   have q152 := Money.payRight _ _ _ (Money.scale 23985043170000 (Real.log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 81920000 20480000 (Real.log 1))
   have q153 := Money.payRight _ _ _ (Money.scale 16619148999876 1) _ q152
   have q154 := Money.payLeft _ _ _ q103 _ (Money.payLeft _ _ _ q118 _ q153)
   let q155 := q112 + (q127 + (Money.scale 122880000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 20480000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 0 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 122880000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0)))))
   have q156 := Money.payLeaf 23985022690000 20480000 (Real.log (Money.NormLemma.qp 1 0))
   have q157 := Money.payLeft _ _ _ (Money.scale 102400000 (Real.log 1)) _ q156
   have q158 := Money.payRight _ _ _ (Money.scale 16619148999876 1) _ q157
   have q159 := Money.payLeft _ _ _ q103 _ (Money.payLeft _ _ _ q118 _ q158)
   have q160 := Money.payNeg _ _ _ _ (Money.payLeft _ _ _ q155 _ q159)
   have q161 := Money.payPlus _ _ _ _ _ _ (Money.payLeft _ _ _ q155 _ q154) q160
   have q162 := Money.payLeaf 20480000 20480000 (Real.log (Money.NormLemma.qp 0 1))
   have q163 := Money.payRight _ _ _ (Money.scale 122880000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375))) _ q162
   have q164 := Money.payLeft _ _ _ (Money.scale 0 (Real.log (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 122880000 (Real.log
     (Money.NormLemma.qp 1267650600228229401496703205375 0))) _ q163
   have q165 := Money.payRight _ _ _ q112 _ (Money.payRight _ _ _ q127 _ q164)
   let q166 := Money.scale 16619148999876 1 + (Money.scale 23985043170000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 81920000 (Real.log 1)) + q118 + q103
   have q167 := Money.payLe _ _ _ _ _ _ q161 (Money.payRight _ _ _ q166 _ q165) (@Money.flipEq _ _ (@Money.LogConst.ratLog 0 1))
   have q168 := Money.payRight _ _ _ (Money.scale 122880000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 40960000 (Real.log (Money.NormLemma.qp 0 1))) _ q142
   have q169 := Money.payRight _ _ _ q112 _ (Money.payRight _ _ _ q127 _ q168)
   have q170 := Money.payLeaf 23985043170000 6144000000 (Real.log (Money.NormLemma.qp 1 0))
   have q171 := Money.payLeft _ _ _ (Money.scale 81920000 (Real.log 1)) _ q170
   have q172 := Money.payRight _ _ _ (Money.scale 16619148999876 1) _ q171
   have q173 := Money.payLeft _ _ _ q103 _ (Money.payLeft _ _ _ q118 _ q172)
   let q174 := q112 + (q127 + (Money.scale 122880000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 40960000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 0 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0)))))
   have q175 := Money.payScale 61440000 100 (q166 + q174) (Money.scale 16619148999876 1 + (Money.scale 23991187170000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 81920000 (Real.log 1)) + q118 + q103 + q174) (Real.log
     (Money.NormLemma.qp 1 0)) (Money.payLeft _ _ _ q174 _ q173)
   have q176 := Money.payRight _ _ _ (Money.scale 23991187170000 (Real.log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 81920000 61440000 (Real.log 1))
   have q177 := Money.payRight _ _ _ (Money.scale 16619148999876 1) _ q176
   have q178 := Money.payLeft _ _ _ q103 _ (Money.payLeft _ _ _ q118 _ q177)
   have q179 := Money.payPlus _ _ _ _ _ _ q175 (Money.payLeft _ _ _ q174 _ q178)
   have q180 := Money.payLe _ _ _ _ _ _ (Money.payRight _ _ _ q166 _ q169) q179 (@Money.weakenEq _ _ (@Money.LogConst.splitLog 1267650600228229401496703205375 1 100 0 rfl))
   have q181 := Money.stepLL _ _ _ q151 (Money.stepLL _ _ _ q167 q180)
   have q182 := Money.payLeaf 23980701410000 10485760000 (Real.log (Money.NormLemma.qp 1 0))
   have q183 := Money.payLeft _ _ _ (Money.scale 102400000 (Real.log 1)) _ q182
   have q184 := Money.payRight _ _ _ (Money.scale 16619148999876 1) _ q183
   have q185 := Money.payLeft _ _ _ q103 _ (Money.payLeft _ _ _ q118 _ q184)
   let q186 := Money.scale 16619148999876 1 + (Money.scale 23980701410000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 102400000 (Real.log 1)) + q118 + q103
   have q187 := Money.payScale 40960000 256 (q186 + q174) (Money.scale 16619148999876 1 + (Money.scale 23991187170000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 102400000 (Real.log 1)) + q118 + q103 + q174) (Real.log
     (Money.NormLemma.qp 1 0)) (Money.payLeft _ _ _ q174 _ q185)
   have q188 := Money.payRight _ _ _ (Money.scale 23991187170000 (Real.log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 102400000 40960000 (Real.log 1))
   have q189 := Money.payRight _ _ _ (Money.scale 16619148999876 1) _ q188
   have q190 := Money.payLeft _ _ _ q103 _ (Money.payLeft _ _ _ q118 _ q189)
   have q191 := Money.payPlus _ _ _ _ _ _ q187 (Money.payLeft _ _ _ q174 _ q190)
   have q192 := Money.payRight _ _ _ (Money.scale 122880000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 40960000 (Real.log (Money.NormLemma.qp 0 1))) _ q130
   have q193 := Money.payRight _ _ _ q112 _ (Money.payRight _ _ _ q127 _ q192)
   have q194 := Money.payLe _ _ _ _ _ _ q191 (Money.payRight _ _ _ q186 _ q193) (@Money.flipEq _ _ (@Money.LogConst.splitLog 115792089237316195423570985008687907853269984665640564039457584007913129639935 1 256 0 rfl))
   have q195 := Money.payLeaf 0 286720000 (Real.log (Money.NormLemma.qp 3 0))
   have q196 := Money.payLeft _ _ _ q49 _ (Money.payLeft _ _ _ q111 _ q195)
   let q197 := q127 + (Money.scale 122880000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 40960000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 40960000 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0))))
   have q198 := Money.payRight _ _ _ q186 _ (Money.payLeft _ _ _ q197 _ q196)
   have q199 := Money.payLeaf 23980701410000 573440000 (Real.log (Money.NormLemma.qp 1 0))
   have q200 := Money.payLeft _ _ _ (Money.scale 102400000 (Real.log 1)) _ q199
   have q201 := Money.payRight _ _ _ (Money.scale 16619148999876 1) _ q200
   have q202 := Money.payLeft _ _ _ q103 _ (Money.payLeft _ _ _ q118 _ q201)
   let q203 := Money.scale 0 (Real.log (Money.NormLemma.qp 3 0)) + q111 + q49
   let q204 := q203 + q197
   have q205 := Money.payScale 286720000 2 (q186 + q204) (Money.scale 16619148999876 1 + (Money.scale 23981274850000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 102400000 (Real.log 1)) + q118 + q103 + q204) (Real.log
     (Money.NormLemma.qp 1 0)) (Money.payLeft _ _ _ q204 _ q202)
   have q206 := Money.payRight _ _ _ (Money.scale 23981274850000 (Real.log (Money.NormLemma.qp 1 0))) _ (Money.payLeaf 102400000 286720000 (Real.log 1))
   have q207 := Money.payRight _ _ _ (Money.scale 16619148999876 1) _ q206
   have q208 := Money.payLeft _ _ _ q103 _ (Money.payLeft _ _ _ q118 _ q207)
   have q209 := Money.payPlus _ _ _ _ _ _ q205 (Money.payLeft _ _ _ q204 _ q208)
   have q210 := Money.payLe _ _ _ _ _ _ q198 q209 (@Money.weakenEq _ _ (@Money.LogConst.splitLog 3 1 2 0 rfl))
   have q211 := Money.payLeft _ _ _ (Money.scale 122880000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 40960000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 40960000 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0)))) _ (@Money.payLeft 20480000 _ q57 q126 q52
     (@Money.payLeft 20480000 _ q53 q56 q52 (@Money.payLeaf 0 20480000 q52)))
   let q212 := Money.scale 16619148999876 1 + (Money.scale 23981274850000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1)) + q118 + q103
   have q213 := Money.payRight _ _ _ q212 _ (Money.payRight _ _ _ q203 _ q211)
   have q214 := Money.payLeaf 0 20480000 (Real.log (Money.NormLemma.qp 3 0))
   have q215 := Money.payLeft _ _ _ q49 _ (Money.payLeft _ _ _ q111 _ q214)
   let q216 := Money.scale 0 q52
   let q217 := q216 + q56 + q126 + (Money.scale 122880000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 40960000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 40960000 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0))))
   have q218 := Money.payRight _ _ _ q212 _ (Money.payLeft _ _ _ q217 _ q215)
   let q219 := Money.scale 20480000 (Real.log (Money.NormLemma.qp 3 0)) + q111
   have q220 := Money.payRight _ _ _ q219 _ (@Money.payRight 20480000 q48 _ q43 q47 (@Money.payRight 20480000 _ _ q45 q47 (@Money.payLeaf 20480000 20480000 q47)))
   have q221 := Money.payRight _ _ _ q212 _ (Money.payLeft _ _ _ q217 _ q220)
   have q222 := Money.Translate.rdiv (4 * Nat.cast n) (Nat.cast k)
   have q223 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.qp_nat 3) (Money.NormLemma.rr (Nat.cast n))
   have q224 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ q223 (Money.NormLemma.rr ((Nat.cast k)⁻¹))
   have q225 := Money.NormLemma.tr _ _ _ q224 (@Money.NormLemma.tr _ _ _ (@Money.NormLemma.tiass _ _ _) (@Money.NormLemma.co₂ _ _ _ _ q41 (@Money.NormLemma.rr _) (@Money.NormLemma.ticomm _ _)))
   have q226 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.qp_nat 3) (Money.NormLemma.rr (Nat.cast m))
   have q227 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.qp_nat 12) (Money.NormLemma.rr (Nat.cast k))
   have q228 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ q226 (Money.NormLemma.co Inv.inv _ _ q227)
   have q229 := Money.NormLemma.tr _ _ _ q228 (@Money.NormLemma.tr _ _ q29 (@Money.NormLemma.tiass _ _ q24) (@Money.NormLemma.co₂ _ _ _ _ q26 (@Money.NormLemma.rr _) (@Money.NormLemma.ticomm _ q24)))
   have q230 := Money.NormLemma.tr _ _ _ (Money.Translate.rdiv (4 * Nat.cast m) q4) q229
   have q231 := Money.NormLemma.co₂ HPow.hPow _ _ _ _ q230 (Money.NormLemma.qp_nat 12)
   have q232 := Money.NormLemma.tr _ _ _ q231 (Money.NormLemma.rpnat q29 12)
   have q233 := Money.NormLemma.tr _ _ _ (@Money.Translate.rpowN _ _) q232
   have q234 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.tr _ _ _ q222 q225) q233
   have q235 := Money.NormLemma.tr _ _ _ q234 (@Money.NormLemma.tr _ _ _ (@Money.NormLemma.tiass _ q41 q35) (@Money.NormLemma.co₂ _ _ _ _ q44 (@Money.NormLemma.rr _) (@Money.NormLemma.ticomm q41 q35)))
   have q236 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ q227 (Money.NormLemma.rr ((Nat.cast m)⁻¹))
   have q237 := Money.NormLemma.tr _ _ _ q236 (@Money.NormLemma.tr _ _ q15 (@Money.NormLemma.tiass _ _ _) (@Money.NormLemma.co₂ _ _ _ _ q9 (@Money.NormLemma.rr _) (@Money.NormLemma.ticomm _ _)))
   have q238 := Money.NormLemma.tr _ _ _ (Money.Translate.rdiv q4 (Nat.cast m)) q237
   have q239 := Money.NormLemma.co₂ HPow.hPow _ _ _ _ q238 (Money.NormLemma.qp_nat 15)
   have q240 := Money.NormLemma.tr _ _ _ q239 (Money.NormLemma.rpnat q15 15)
   have q241 := Money.NormLemma.tr _ _ _ (Money.Translate.rpowN (q4 / Nat.cast m) 16) q240
   have q242 := Money.NormLemma.tr _ _ _ (Money.NormLemma.co₂ HMul.hMul _ _ _ _ q235 q241) (@Money.NormLemma.tr _ _ q51 (@Money.NormLemma.tiass _ q44 q18) (@Money.NormLemma.co₂ _ _ _ _ q46 (@Money.NormLemma.rr _)
     (@Money.NormLemma.ticomm q44 q18)))
   have q243 := Money.NormLemma.co Inv.inv _ _ (Money.NormLemma.qp_nat 1)
   have q244 := Money.NormLemma.tr _ _ _ q243 (Money.NormLemma.qp_inv 1 0)
   have q245 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.rr 1) q244
   have q246 := Money.NormLemma.tr _ _ _ q245 (Money.NormLemma.ti1' (Money.NormLemma.qp 0 1))
   have q247 := Money.NormLemma.tr _ _ _ (Money.Translate.rdiv 1 2) q246
   have q251 := Money.payLeft _ _ _ q102 _ (@Money.payRight 266240000 _ q76 q79 _ (@Money.payLeft 266240000 _ _ q75 _ (@Money.payLeaf 61440000 266240000 _)))
   let q252 := Money.scale 40960000 q12
   let q253 := q11 + q252
   let q254 := Money.scale 16619148999876 1 + (Money.scale 23981274850000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1)) + (q72 + q253)
   let q255 := q219 + (q43 + (q45 + Money.scale 40960000 q47)) + q217
   have q256 := Money.payLeft _ _ _ q255 _ (Money.payRight _ _ _ q254 _ q251)
   have q257 := Money.payRight _ _ _ (Money.scale 16619148999876 1 + (Money.scale 23981274850000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1))) _ (@Money.payRight 266240000 q253 _ q72 q12
     (@Money.payRight 266240000 q252 _ q11 q12 (@Money.payLeaf 40960000 266240000 q12)))
   have q258 := Money.payLeft _ _ _ q255 _ (Money.payLeft _ _ _ q103 _ q257)
   have q259 := Money.payRight _ _ _ (q79 + (Money.scale 61440000 (Real.log (Money.NormLemma.qp 12 0)) + q75)) _ (@Money.payLeft 266240000 q95 _ q101 q22 q87)
   have q260 := Money.payLeft _ _ _ q255 _ (Money.payRight _ _ _ q254 _ q259)
   have q261 := Money.Translate.n_lt _ _ _ _ Money.Translate.nzero (Money.NormLemma.rr (Nat.cast k))
   have q262 := Money.DB.Same.pos (Money.DB.scaleSame 12 0 (Nat.cast k)) (Money.Translate.yes _ _ q261 hk)
   have q263 := Money.payLe _ _ _ _ _ _ (Money.payPlus _ _ _ _ _ _ q256 q258) q260 (Money.flipEq _ _ (Money.DB.mulLogP _ _ q262))
   have q266 := Money.payRight _ _ _ (Money.scale 61440000 (Real.log (Money.NormLemma.qp 12 0))) _ (Money.payLeaf 0 20480000 q19)
   let q267 := q23 + q86
   let q268 := q267 + q101
   have q269 := Money.payLeft _ _ _ q268 _ (Money.payRight _ _ _ q79 _ q266)
   have q270 := Money.payLeft _ _ _ (q219 + q49 + q217) _ (Money.payRight _ _ _ q254 _ q269)
   have q271 := Money.payRight _ _ _ q219 _ (@Money.payRight 20480000 q48 _ q43 _ (@Money.payLeft 20480000 q45 _ _ _ (@Money.payLeaf 20480000 20480000 _)))
   let q272 := q79 + (Money.scale 61440000 (Real.log (Money.NormLemma.qp 12 0)) + q20)
   let q273 := q254 + (q272 + q268)
   have q274 := Money.payRight _ _ _ q273 _ (Money.payLeft _ _ _ q217 _ q271)
   have q279 := fun (q275 : 0 < q51) => have q278 := (fun (q276 : q46 ≤ 0) => have q277 := (Money.DB.Same.np (Money.DB.scaleSame 3 0 q46) q276 :); (Money.absurdLe _ _ q277 q275 :) :); (Money.refuteLe _ _ q278 :)
   have q282 := Money.payLeft _ _ _ q217 _ (@Money.payLeft 20480000 q219 _ q49 q36 (@Money.payRight 20480000 q111 _ _ q36 (@Money.payLeft 20480000 q98 q37 _ q36 (Money.payLeaf 0 20480000 q36))))
   let q283 := q37 + Money.scale 0 q38
   let q284 := Money.scale 20480000 (Real.log (Money.NormLemma.qp 3 0)) + q283
   have q285 := Money.payRight _ _ _ q284 _ (@Money.payLeft 20480000 q43 _ q48 _ (@Money.payLeft 20480000 q42 _ _ _ (@Money.payLeaf 20480000 20480000 _)))
   have q286 := Money.payRight _ _ _ q273 _ (Money.payLeft _ _ _ q217 _ q285)
   have q287 := Money.payPlus _ _ _ _ _ _ (Money.payRight _ _ _ q273 _ q282) q286
   have q293 := fun (q288 : 0 < q46) (q289 : 0 ≤ q18) => have q292 := (fun (q290 : q44 ≤ 0) => Money.absurdLe _ _ (Money.DB.mulNB _ _ q289 q290) q288 :); (Money.refuteLe _ _ q292 :)
   have q296 := Money.payRight _ _ _ q267 _ (@Money.payRight 266240000 q31 _ q28 q30 (@Money.payLeaf 266240000 266240000 q30))
   have q297 := Money.payRight _ _ _ q254 _ (Money.payRight _ _ _ q272 _ q296)
   let q298 := Money.scale 40960000 (Real.log q41) + Money.scale 61440000 (Real.log (Nat.cast n)) + q48
   have q299 := Money.payLeft _ _ _ q217 _ (@Money.payLeft 266240000 q284 _ q298 _ (@Money.payLeft 266240000 _ _ q283 _ (@Money.payLeaf 20480000 266240000 _)))
   have q300 := Money.payRight _ _ _ (q254 + (q272 + (q267 + q32))) _ q299
   have q301 := Money.payRight _ _ _ q272 _ (@Money.payRight 266240000 q32 _ q267 q27 (@Money.payLeft 266240000 q28 _ q31 q27 (@Money.payLeaf 266240000 266240000 q27)))
   let q302 := Money.scale 286720000 (Real.log (Money.NormLemma.qp 3 0)) + q283
   have q303 := Money.payLeft _ _ _ (q302 + q298 + q217) _ (Money.payRight _ _ _ q254 _ q301)
   have q308 := fun (q304 : 0 < q35) => have q307 := (fun (q305 : q29 ≤ 0) => Money.absurdLe _ _ (Money.DB.Same.np (Money.DB.oddSame q29 6) q305) q304 :); (Money.refuteLe _ _ q307 :)
   have q314 := fun (q309 : 0 < q44) (q310 : 0 ≤ q41) => have q313 := (fun (q311 : q35 ≤ 0) => Money.absurdLe _ _ (Money.DB.mulBN _ _ q311 q310) q309 :); (Money.refuteLe _ _ q313 :)
   have q315 := Money.Translate.nn _ _ (Money.NormLemma.rr (Nat.cast k))
   have q316 := Money.DB.Same.nn (Money.DB.invSame (Nat.cast k)) q315
   have q317 := Money.Translate.nn _ _ (Money.NormLemma.rr (Nat.cast n))
   have q322 := Money.payRight _ _ _ q302 _ (@Money.payLeft 20480000 q43 _ q48 _ (@Money.payLeft 20480000 q42 _ _ _ (@Money.payLeaf 20480000 20480000 _)))
   let q323 := q267 + (Money.scale 532480000 q27 + q31)
   let q324 := q254 + (q272 + q323)
   have q325 := Money.payRight _ _ _ q324 _ (Money.payLeft _ _ _ q217 _ q322)
   have q326 := Money.payRight _ _ _ q37 _ (Money.payLeaf 0 20480000 q38)
   have q327 := Money.payRight _ _ _ (Money.scale 286720000 (Real.log (Money.NormLemma.qp 3 0))) _ q326
   have q328 := Money.payLeft _ _ _ q217 _ (Money.payLeft _ _ _ q49 _ q327)
   have q329 := Money.payRight _ _ _ q40 _ (@Money.payLeft 20480000 q43 _ q48 _ (@Money.payRight 20480000 _ _ q42 _ (@Money.payLeaf 61440000 20480000 _)))
   have q330 := Money.payRight _ _ _ q324 _ (Money.payLeft _ _ _ q217 _ q329)
   have q331 := Money.payPlus _ _ _ _ _ _ (Money.payRight _ _ _ q324 _ q328) q330
   have q337 := fun (q332 : 0 < q44) (q333 : 0 ≤ q35) => have q336 := (fun (q334 : q41 ≤ 0) => Money.absurdLe _ _ (Money.DB.mulNB _ _ q333 q334) q332 :); (Money.refuteLe _ _ q336 :)
   have q338 := Money.DB.Same.nn (Money.DB.scaleSame 12 0 (Nat.cast k)) q315
   have q339 := Money.Translate.nn _ _ (Money.NormLemma.rr (Nat.cast m))
   have q340 := Money.DB.mulNN _ _ (Money.DB.Same.nn (Money.DB.invSame q21) q338) q339
   have q341 := Money.DB.Same.nn (Money.DB.scaleSame 3 0 q26) q340
   let q344 := q40 + (q42 + Money.scale 81920000 (Real.log (Nat.cast n)) + q48)
   let q345 := q344 + q217
   have q346 := Money.payLeft _ _ _ q345 _ (@Money.payRight 327680000 _ _ q254 q16 (@Money.payLeft 327680000 _ q272 q323 q16 (@Money.payLeft 327680000 q17 q79 _ q16 (Money.payLeaf 327680000 327680000 q16))))
   have q347 := Money.payLeaf 61440000 327680000 (Real.log (Money.NormLemma.qp 12 0))
   have q348 := Money.payRight _ _ _ q17 _ (Money.payLeft _ _ _ q20 _ q347)
   have q349 := Money.payRight _ _ _ q254 _ (Money.payLeft _ _ _ q323 _ q348)
   have q350 := Money.payLeft _ _ _ q252 _ (Money.payLeaf 327680000 327680000 q10)
   have q351 := Money.payRight _ _ _ (Money.scale 16619148999876 1 + (Money.scale 23981274850000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1))) _ (Money.payRight _ _ _ q72 _ q350)
   let q352 := q17 + (Money.scale 389120000 (Real.log (Money.NormLemma.qp 12 0)) + q20)
   have q353 := Money.payLeft _ _ _ q345 _ (Money.payLeft _ _ _ (q352 + q323) _ q351)
   have q354 := Money.payPlus _ _ _ _ _ _ (Money.payLeft _ _ _ q345 _ q349) q353
   have q360 := fun (q355 : 0 < q18) (q356 : 0 ≤ q15) => have q359 := (fun (q357 : q15 ≤ 0) => Money.absurdLe _ _ (Money.DB.powZero _ 15 q356 q357) q355 :); (Money.refuteLe _ _ q359 :)
   have q366 := fun (q361 : 0 < q46) (q362 : 0 ≤ q44) => have q365 := (fun (q363 : q18 ≤ 0) => Money.absurdLe _ _ (Money.DB.mulBN _ _ q363 q362) q361 :); (Money.refuteLe _ _ q365 :)
   have q368 := Money.DB.Same.nn (Money.DB.invSame (Nat.cast m)) q339
   have q369 := Money.DB.Same.nn (Money.DB.scaleSame 12 0 q9) (Money.DB.mulNN _ _ q368 q315)
   have q372 := Money.payRight _ _ _ q352 _ (@Money.payRight 266240000 q32 _ q267 q27 (@Money.payLeft 266240000 q28 _ q31 q27 (@Money.payLeaf 266240000 266240000 q27)))
   let q373 := Money.scale 655360000 q10 + q252
   let q374 := Money.scale 16619148999876 1 + (Money.scale 23981274850000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1)) + (q72 + q373)
   have q375 := Money.payLeft _ _ _ q345 _ (Money.payRight _ _ _ q374 _ q372)
   have q376 := Money.payRight _ _ _ q65 _ (Money.payLeaf 0 266240000 q7)
   have q377 := Money.payRight _ _ _ (Money.scale 16619148999876 1 + (Money.scale 23981274850000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1))) _ (Money.payLeft _ _ _ q373 _ q376)
   let q378 := q352 + q33
   have q379 := Money.payLeft _ _ _ q345 _ (Money.payLeft _ _ _ q378 _ q377)
   have q380 := Money.payPlus _ _ _ _ _ _ (@Money.payLeft 266240000 _ _ q345 q25 (@Money.payRight 266240000 _ _ q374 q25 (@Money.payRight 266240000 _ q33 q352 q25 (Money.payLeft _ _ _ q32 _ q83)))) q379
   have q385 := fun (q381 : 0 < q29) => have q384 := (fun (q382 : q26 ≤ 0) => have q383 := (Money.DB.Same.np (Money.DB.scaleSame 3 0 q26) q382 :); (Money.absurdLe _ _ q383 q381 :) :); (Money.refuteLe _ _ q384 :)
   let q388 := Money.scale 266240000 q7
   have q389 := Money.payRight _ _ _ (Money.scale 16619148999876 1 + (Money.scale 23981274850000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1))) _ (Money.payRight _ _ _ (q65 + q388) _ q350)
   have q390 := Money.payLeft _ _ _ q345 _ (Money.payLeft _ _ _ q378 _ q389)
   have q391 := Money.payLeft _ _ _ q388 _ (Money.payLeaf 0 327680000 q6)
   have q392 := Money.payRight _ _ _ (Money.scale 16619148999876 1 + (Money.scale 23981274850000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1))) _ (Money.payLeft _ _ _ q253 _ q391)
   have q393 := Money.payLeft _ _ _ q345 _ (Money.payLeft _ _ _ q378 _ q392)
   have q394 := Money.payRight _ _ _ q11 _ (Money.payLeaf 40960000 327680000 q12)
   let q395 := Money.scale 327680000 q6 + q388
   have q396 := Money.payRight _ _ _ (Money.scale 16619148999876 1 + (Money.scale 23981274850000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1))) _ (Money.payRight _ _ _ q395 _ q394)
   have q397 := Money.payLeft _ _ _ q345 _ (Money.payLeft _ _ _ q378 _ q396)
   have q402 := fun (q398 : 0 < q15) => have q401 := (fun (q399 : q9 ≤ 0) => have q400 := (Money.DB.Same.np (Money.DB.scaleSame 12 0 q9) q399 :); (Money.absurdLe _ _ q400 q398 :) :); (Money.refuteLe _ _ q401 :)
   have q406 := Money.payLeft _ _ _ (Money.scale 122880000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 40960000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 40960000 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0)))) _ (@Money.payLeft 40960000 _ _ q126 q55
     (@Money.payRight 40960000 _ q56 q216 q55 (@Money.payLeaf 0 40960000 q55)))
   let q407 := q395 + (q11 + Money.scale 368640000 q12)
   let q408 := Money.scale 16619148999876 1 + (Money.scale 23981274850000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1)) + q407 + q378
   have q409 := Money.payRight _ _ _ q408 _ (Money.payRight _ _ _ q344 _ q406)
   have q410 := Money.payLeaf 0 40960000 (Real.log (Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935))
   let q411 := Money.scale 0 q55
   let q412 := q216 + q411
   have q413 := Money.payRight _ _ _ q412 _ (Money.payLeft _ _ _ q60 _ q410)
   have q414 := Money.payLeft _ _ _ (Money.scale 122880000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 40960000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 40960000 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0)))) _ q413
   have q415 := Money.payRight _ _ _ q408 _ (Money.payRight _ _ _ q344 _ q414)
   have q416 := Money.payLeaf 81920000 40960000 (Real.log (Nat.cast n))
   have q417 := Money.payLeft _ _ _ q48 _ (Money.payRight _ _ _ q42 _ q416)
   let q418 := q412 + q61
   let q419 := q418 + (Money.scale 122880000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 40960000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 40960000 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0))))
   have q420 := Money.payLeft _ _ _ q419 _ (Money.payRight _ _ _ q40 _ q417)
   have q421 := Money.payPlus _ _ _ _ _ _ q415 (Money.payRight _ _ _ q408 _ q420)
   have q422 := Money.DB.scaleSame 0 115792089237316195423570985008687907853269984665640564039457584007913129639935 (Nat.cast n)
   have q428 := fun (q423 : 0 < q41) (q424 : @LE.le ℝ _ 0 ((Nat.cast k)⁻¹)) => have q427 := (fun (q425 : @LE.le ℝ _ (Nat.cast n) 0) => Money.absurdLe _ _ (Money.DB.mulNB _ _ q424 q425) q423 :); (Money.refuteLe _ _ q427 :)
   have q431 := Money.payLeft _ _ _ (Money.scale 40960000 (Real.log (Money.NormLemma.qp 0 1))) _ q146
   have q432 := Money.payLeft _ _ _ (Money.scale 40960000 (Real.log (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log
     (Money.NormLemma.qp 1267650600228229401496703205375 0))) _ q431
   have q433 := Money.payRight _ _ _ q50 _ (Money.payRight _ _ _ q418 _ q432)
   have q434 := Money.payRight _ _ _ q40 _ (@Money.payLeft 61440000 q43 _ q48 _ (@Money.payRight 61440000 _ _ q42 _ (@Money.payLeaf 61440000 61440000 _)))
   have q435 := Money.payRight _ _ _ q408 _ (Money.payLeft _ _ _ q419 _ q434)
   have q436 := Money.payPlus _ _ _ _ _ _ (Money.payRight _ _ _ q408 _ q433) q435
   have q437 := Money.payLeft _ _ _ (Money.scale 61440000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 40960000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 40960000 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0)))) _
     (@Money.payRight 61440000 q61 _ q412 q59 (@Money.payRight 61440000 q60 _ _ q59 (@Money.payLeaf 61440000 61440000 q59)))
   have q438 := Money.payRight _ _ _ q408 _ (Money.payRight _ _ _ q50 _ q437)
   have q439 := Money.DB.scaleSame 0 1267650600228229401496703205375 (Nat.cast n)
   have q442 := Money.payLeft _ _ _ (Money.scale 23981274850000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1)) _ (Money.payLeaf 0 16619148999876 1)
   have q443 := Money.payLeft _ _ _ q378 _ (Money.payLeft _ _ _ q407 _ q442)
   let q444 := Money.scale 40960000 (Real.log (Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935)) + Money.scale 122880000 q59
   let q445 := q412 + q444
   let q446 := q50 + (q445 + (Money.scale 61440000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 40960000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 40960000 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0)))))
   let q447 := Money.scale 0 1 + (Money.scale 23981274850000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1)) + q407 + q378 + q446
   have q448 := Money.payScale 2397799596 6931 q447 (q408 + q446) 1 (Money.payLeft _ _ _ q446 _ q443)
   have q449 := Money.payLeaf 23981274850000 23977995960000 (Real.log (Money.NormLemma.qp 1 0))
   have q450 := Money.payLeft _ _ _ (Money.scale 389120000 (Real.log 1)) _ q449
   have q451 := Money.payLeft _ _ _ q407 _ (Money.payRight _ _ _ (Money.scale 0 1) _ q450)
   have q452 := Money.payLeft _ _ _ q446 _ (Money.payLeft _ _ _ q378 _ q451)
   let q453 := Money.scale 0 1 + (Money.scale 47959270810000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1)) + q407 + q378 + q446
   have q454 := Money.payScale 2397799596 10000 q447 q453 (Real.log (Money.NormLemma.qp 1 0)) q452
   have q455 := Money.payLt _ _ _ _ _ _ q448 q454 Money.LogConst.lower
   have q456 := Money.payLeaf 23984733880000 23974536930000 (Real.log (Money.NormLemma.qp 1 0))
   have q457 := Money.payLeft _ _ _ (Money.scale 389120000 (Real.log 1)) _ q456
   have q458 := Money.payLeft _ _ _ q407 _ (Money.payRight _ _ _ (Money.scale 0 1) _ q457)
   have q459 := Money.payLeft _ _ _ q446 _ (Money.payLeft _ _ _ q378 _ q458)
   let q460 := Money.scale 0 1 + (Money.scale 23984733880000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1)) + q407 + q378 + q446
   have q461 := Money.payScale 2397453693 10000 q460 q453 (Real.log (Money.NormLemma.qp 1 0)) q459
   have q462 := Money.payLeft _ _ _ (Money.scale 23984733880000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1)) _ (Money.payLeaf 0 16619148999876 1)
   have q463 := Money.payLeft _ _ _ q378 _ (Money.payLeft _ _ _ q407 _ q462)
   let q464 := Money.scale 16619148999876 1 + (Money.scale 23984733880000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1)) + q407 + q378
   have q465 := Money.payScale 2397453693 6932 q460 (q464 + q446) 1 (Money.payLeft _ _ _ q446 _ q463)
   have q466 := Money.payLt _ _ _ _ _ _ q461 q465 Money.LogConst.upper
   have q468 := Money.payRight _ _ _ (Money.scale 61440000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375))) _ q162
   have q469 := Money.payLeft _ _ _ (Money.scale 40960000 (Real.log (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log
     (Money.NormLemma.qp 1267650600228229401496703205375 0))) _ q468
   have q470 := Money.payRight _ _ _ q50 _ (Money.payRight _ _ _ q445 _ q469)
   have q471 := Money.payLeft _ _ _ (Money.scale 61440000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 20480000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 40960000 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0)))) _
     (@Money.payLeft 20480000 q412 _ q444 q52 (@Money.payLeft 20480000 q216 q53 q411 q52 (@Money.payLeaf 0 20480000 q52)))
   have q472 := Money.payRight _ _ _ q464 _ (Money.payRight _ _ _ q50 _ q471)
   have q475 := Money.payRight _ _ _ (Money.scale 16619148999876 1 + (Money.scale 23984733880000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1))) _ (@Money.payRight 40960000 q13 _ q395 q12
     (@Money.payRight 40960000 _ _ q11 q12 (@Money.payLeaf 327680000 40960000 q12)))
   have q476 := Money.payLeft _ _ _ (q50 + (q53 + q411 + q444 + (Money.scale 61440000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 20480000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 40960000
     (Real.log (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0)))))) _
     (Money.payLeft _ _ _ q378 _ q475)
   have q477 := Money.payLeft _ _ _ (Money.scale 61440000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 20480000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 40960000 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0)))) _ (@Money.payLeft 40960000 _ q57 q444 q55
     (@Money.payRight 40960000 q411 q56 q53 q55 (@Money.payLeaf 0 40960000 q55)))
   let q478 := q395 + q13
   let q479 := Money.scale 16619148999876 1 + (Money.scale 23984733880000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1)) + q478 + q378
   have q480 := Money.payRight _ _ _ q479 _ (Money.payRight _ _ _ q50 _ q477)
   let q482 : ℝ := Int.cast ⌊q54⌋
   have q485 := Money.payRight _ _ _ (Money.scale 1 q54) _ (Money.payLeaf 0 1 q482)
   have q486 := Money.payRight _ _ _ (Money.scale 1 (Nat.cast k)) _ q485
   let q487 := Money.scale 0 q482
   have q488 := Money.payLeft _ _ _ q487 _ (Money.payLeaf 1 1 q54)
   have q489 := Money.payRight _ _ _ (Money.scale 1 (Nat.cast k)) _ q488
   have q493 := fun (q481 : q482 ≤ q54) (q483 : Nat.cast k ≤ q482) => have q492 := (fun (q484 : q54 < Nat.cast k) => have q490 := (Money.stepTL _ _ _ (@Money.payLt 0 _ _ _ q54 _ q489 (@Money.payLeft 1 _ _ _ _ (@Money.payLeaf 1 1 _)) q484)
     (@Money.payLe 1 _ _ _ _ q482 (@Money.payLeft 1 _ _ _ _ (@Money.payLeaf 1 1 _)) q486 q483) :); have q491 := (Money.stepLT _ _ _ (Money.payLe _ _ _ _ _ _ q486 q489 q481) q490 :); (Money.crash _ q491 :) :); (Money.refuteLt _ _ q492 :)
   have q494 := (by ring : (HDiv.hDiv (α := ℝ) (Nat.cast n) (Nat.cast (OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 256))) = HMul.hMul (α := ℝ) (Nat.cast n) (Nat.cast (OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 256)))⁻¹ :))
   have q495 := Money.NormLemma.tr _ _ _ (Money.Translate.rpowN (Nat.cast 2) 256) (@Money.NormLemma.tr _ _ _ (@Money.NormLemma.co₂ _ _ _ _ _ (Money.NormLemma.qp_nat 1) (@Money.NormLemma.qp_nat 255)) (@Money.NormLemma.tr _ _ _
     (@Money.NormLemma.rpnat _ 255) (@Money.NormLemma.qp_pow 1 0 256 115792089237316195423570985008687907853269984665640564039457584007913129639935 0 rfl)))
   have q496 := Money.NormLemma.tr _ _ _ (Money.Translate.npow 2 256) q495
   have q497 := Money.NormLemma.qp_inv 115792089237316195423570985008687907853269984665640564039457584007913129639935 0
   have q498 := Money.NormLemma.tr _ _ _ (Money.NormLemma.co Inv.inv _ _ q496) q497
   have q499 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.rr (Nat.cast n)) q498
   have q500 := Money.NormLemma.tr _ _ _ q499 (@Money.NormLemma.ticomm _ _)
   have q501 := Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ (Money.NormLemma.tr _ _ _ q494 q500)
   have q502 := Money.NormLemma.tr _ _ _ (Money.Translate.ndiv n (2 ^ 256 :)) q501
   have q503 := Money.Translate.n_le _ _ _ _ (Money.NormLemma.rr (Nat.cast k)) q502
   have q504 := Money.protectCut _ q493 (Money.DB.floorA q54) (Money.Translate.yes _ _ q503 le)
   have q505 := Money.Bridge.cmpLe _ _ _ (Money.Bridge.right (Nat.cast k)) _ _ _ (Money.Bridge.right q54) (Money.Translate.yes _ _ q261 hk) q504
   have q507 := Money.payRight _ _ _ (Money.scale 40960000 (Real.log (Money.NormLemma.qp 0 115792089237316195423570985008687907853269984665640564039457584007913129639935))) _ (Money.payLeaf 61440000 61440000 q59)
   have q508 := Money.payLeft _ _ _ (Money.scale 61440000 (Real.log (Money.NormLemma.qp 0 1267650600228229401496703205375)) + Money.scale 20480000 (Real.log (Money.NormLemma.qp 0 1)) + (Money.scale 40960000 (Real.log
     (Money.NormLemma.qp 115792089237316195423570985008687907853269984665640564039457584007913129639935 0)) + Money.scale 61440000 (Real.log (Money.NormLemma.qp 1267650600228229401496703205375 0)))) _ (Money.payRight _ _ _ q57 _ q507)
   have q509 := Money.payRight _ _ _ q479 _ (Money.payRight _ _ _ q50 _ q508)
   have q510 := Money.payLeaf 23984733880000 61440000 (Real.log (Money.NormLemma.qp 1 0))
   have q511 := Money.payLeft _ _ _ (Money.scale 389120000 (Real.log 1)) _ q510
   have q512 := Money.payRight _ _ _ (Money.scale 16619148999876 1) _ q511
   have q513 := Money.payLeft _ _ _ q378 _ (Money.payLeft _ _ _ q478 _ q512)
   have q514 := Money.payScale 61440000 1 (q479 + q63) (Money.scale 16619148999876 1 + (Money.scale 23984795320000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1)) + q478 + q378 + q63) (Real.log
     (Money.NormLemma.qp 1 0)) (Money.payLeft _ _ _ q63 _ q513)
   have q515 := Money.payRight _ _ _ (Money.scale 16619148999876 1 + (Money.scale 23984795320000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1))) _ (@Money.payLeft 61440000 q395 _ q13 q7
     (@Money.payRight 61440000 q388 _ _ q7 (@Money.payLeaf 266240000 61440000 q7)))
   have q516 := Money.payLeft _ _ _ q63 _ (Money.payLeft _ _ _ q378 _ q515)
   have q517 := Money.Bridge.dyadic _ _ _ (Money.Bridge.right (Nat.cast m)) 1
   let q519 := Money.scale 115792089237316195423570985008687907853269984665640564039457584007913129639936 q54
   let q520 := Money.scale 1 (Nat.cast n)
   let q523 : ℝ := Int.cast ⌊q58⌋
   have q530 := Money.payLeaf 0 115792089237316195423570985008687907853269984665640564039457584007913129639936 q54
   let q531 := Money.scale 2535301200456458802993406410752 (Nat.cast m)
   let q532 := Money.scale 802670762593075866676194068080224577238867533684648217301156256379306514831114240 1 + q520
   have q533 := Money.payRight _ _ _ q532 _ (Money.payRight _ _ _ q531 _ q530)
   let q534 := Money.scale 115792089237316195423570985008687907853269984665640564039457584007913129639936 q482
   let q535 := q534 + Money.scale 2535301200456458802993406410752 q58
   let q536 := Money.scale 2535301200456458802993406410752 q523 + Money.scale 1157920892373161954235709850086879078532699846631052628390011252049197232291840000 (Real.log (Money.NormLemma.qp 1 0))
   let q537 := q535 + q536
   let q538 := Money.scale 0 q54
   let q539 := q531 + q538
   let q540 := q532 + q539
   let q541 := q540 + q537
   let q542 := q531 + q519
   have q543 := Money.payScale 1 115792089237316195423570985008687907853269984665640564039457584007913129639936 q541 (q532 + q542 + q537) q54 (Money.payLeft _ _ _ q537 _ q533)
   have q544 := Money.payLeft _ _ _ q537 _ (@Money.payLeft 1 q532 _ q539 _ (@Money.payRight 1 q520 _ _ _ (@Money.payLeaf 1 1 _)))
   have q545 := Money.payScale 1 1 q541 (Money.scale 802670762593075866676194068080224577238867533684648217301156256379306514831114240 1 + Money.scale 2 (Nat.cast n) + q539 + q537) (Nat.cast n) q544
   have q547 := Money.payRight _ _ _ q540 _ (@Money.payLeft 1267650600228229401496703205376 q535 _ q536 q58 (@Money.payRight 1267650600228229401496703205376 _ _ q534 q58
     (@Money.payLeaf 2535301200456458802993406410752 1267650600228229401496703205376 q58)))
   let q548 := Money.scale 3802951800684688204490109616128 q58
   let q549 := q534 + q548
   have q550 := Money.payScale 1 1267650600228229401496703205376 q541 (q540 + (q549 + q536)) q58 q547
   have q552 := Money.payRight _ _ _ q540 _ (@Money.payRight 2535301200456458802993406410752 _ q536 q549 q523 (@Money.payLeft 2535301200456458802993406410752 _ _ _ q523 (@Money.payLeaf 0 2535301200456458802993406410752 q523)))
   let q553 := Money.scale 0 q523
   let q554 := q553 + Money.scale 1157920892373161954235709850086879078532699846631052628390011252049197232291840000 (Real.log (Money.NormLemma.qp 1 0))
   let q555 := q549 + q554
   have q556 := Money.payLeft _ _ _ q555 _ (@Money.payRight 2535301200456458802993406410752 q539 _ q532 _ (@Money.payLeft 2535301200456458802993406410752 q531 _ q538 _
     (@Money.payLeaf 2535301200456458802993406410752 2535301200456458802993406410752 _)))
   have q558 := Money.payRight _ _ _ (q532 + (Money.scale 5070602400912917605986812821504 (Nat.cast m) + q538)) _ (@Money.payLeft 115792089237316195423570985008687907853269984665640564039457584007913129639936 _ q549 q554 q482
     (@Money.payLeft 115792089237316195423570985008687907853269984665640564039457584007913129639936 q487 q534 q548 q482 (@Money.payLeaf 0 115792089237316195423570985008687907853269984665640564039457584007913129639936 q482)))
   have q561 := Money.payLeaf 115792089237316195423570985008687907853269984665640564039457584007913129639936 802554970503838550480770497095215889331014263699982576737116798795298601701474304 1
   let q562 := Money.scale 5070602400912917605986812821504 (Nat.cast m) + q519
   have q563 := Money.payLeft _ _ _ q562 _ (Money.payLeft _ _ _ q520 _ q561)
   let q564 := q487 + q548
   let q565 := q564 + q554
   let q566 := Money.scale 115792089237316195423570985008687907853269984665640564039457584007913129639936 1 + q520 + q562
   let q567 := q566 + q565
   have q568 := Money.payScale 115792089237316195423570985008687907853269984663105262839001125204919723229184 6931 q567 (q532 + q562 + q565) 1 (Money.payLeft _ _ _ q565 _ q563)
   have q569 := Money.payRight _ _ _ q566 _ (@Money.payRight 1157920892373161954235709850086879078532699846631052628390011252049197232291840000 q554 _ q564 _
     (@Money.payRight 1157920892373161954235709850086879078532699846631052628390011252049197232291840000 _ _ q553 _
     (@Money.payLeaf 1157920892373161954235709850086879078532699846631052628390011252049197232291840000 1157920892373161954235709850086879078532699846631052628390011252049197232291840000 _)))
   have q570 := Money.payScale 115792089237316195423570985008687907853269984663105262839001125204919723229184 10000 q567 (q566 + (q564 + (q553 + Money.scale 2315841784746323908471419700173758157065399693262105256780022504098394464583680000
     (Real.log (Money.NormLemma.qp 1 0))))) (Real.log (Money.NormLemma.qp 1 0)) q569
   have q571 := Money.payLeaf 115792089237316195423570985008687907853269984665640564039457584007913129639936 802670762593075866676194068080224577238867533684645681999955799920503521424703488 1
   have q572 := Money.payLeft _ _ _ q562 _ (Money.payLeft _ _ _ q520 _ q571)
   have q573 := Money.payScale 115792089237316195423570985008687907853269984663105262839001125204919723229184 6932 q567 (Money.scale 802786554682313182871617639065233265146720803669311322563995257504511434554343424 1 + q520 + q562 + q565) 1
     (Money.payLeft _ _ _ q565 _ q572)
   have q575 := Money.payLeaf 802670762593075866676194068080224577238867533684645681999955799920503521424703488 115792089237316195423570985008687907853269984665640564039457584007913129639936 1
   have q576 := Money.payLeft _ _ _ q562 _ (Money.payLeft _ _ _ q520 _ q575)
   have q577 := Money.payLeaf 0 115792089237316195423570985008687907853269984665640564039457584007913129639936 q482
   have q578 := Money.payLeft _ _ _ q554 _ (Money.payLeft _ _ _ q548 _ q577)
   let q579 := Money.scale 802670762593075866676194068080224577238867533684645681999955799920503521424703488 1 + q520
   let q580 := q579 + q562
   have q582 := Money.payLeaf 2535301200456458802993406410752 2535301200456458802993406410752 (Nat.cast m)
   have q583 := Money.payRight _ _ _ q579 _ (Money.payLeft _ _ _ q519 _ q582)
   let q584 := q579 + q542
   have q585 := Money.payScale 1267650600228229401496703205376 2 (q584 + q555) (q580 + q555) (Nat.cast m) (Money.payLeft _ _ _ q555 _ q583)
   have q586 := Money.payRight _ _ _ q584 _ (@Money.payLeft 1267650600228229401496703205376 q549 _ q554 q58 (@Money.payRight 1267650600228229401496703205376 q548 _ q534 q58
     (@Money.payLeaf 3802951800684688204490109616128 1267650600228229401496703205376 q58)))
   have q587 := Money.payRight _ _ _ q584 _ (@Money.payLeft 2535301200456458802993406410752 q535 _ q554 q58 (@Money.payRight 2535301200456458802993406410752 _ _ q534 q58
     (@Money.payLeaf 2535301200456458802993406410752 2535301200456458802993406410752 q58)))
   have q588 := Money.payLeaf 0 2535301200456458802993406410752 q523
   have q589 := Money.payLeft _ _ _ (Money.scale 1157920892373161954235709850086879078532699846631052628390011252049197232291840000 (Real.log (Money.NormLemma.qp 1 0))) _ q588
   have q590 := Money.payRight 2535301200456458802993406410752 (q535 + q554) q537 q584 q523 (Money.payRight _ _ _ q535 _ q589)
   have q591 := Money.payLeaf 802670762593075866676194068080224577238867533684645681999955799920503521424703488 2535301200456458802993406410752 1
   have q592 := Money.payLeft _ _ _ q542 _ (Money.payLeft _ _ _ q520 _ q591)
   have q593 := Money.payPlus _ _ _ _ _ _ q590 (Money.payLeft _ _ _ q537 _ q592)
   have q597 := fun (q518 : q519 = q520) (q521 : Money.scale 1267650600228229401496703205376 q58 = q520) (q522 : Nat.cast m = q523) (q524 : q482 ≤ q54) (q525 : Money.scale 6931 1 < Money.scale 10000 (Real.log (Money.NormLemma.qp 1 0)))
     (q526 : Money.scale 10000 (Real.log (Money.NormLemma.qp 1 0)) < Money.scale 6932 1) (q527 : 1 ≤ q482) (q528 : q58 < q523 + 1) => have q546 := (Money.payLe _ _ _ _ _ _ q543 q545 (Money.weakenEq _ _ q518) :);
     have q551 := (Money.payLe _ _ _ _ _ _ q545 q550 (@Money.flipEq _ q520 q521) :); have q557 := (Money.payLe _ _ _ _ _ _ q552 q556 (Money.flipEq _ _ q522) :); have q559 := (Money.payLe _ _ _ _ _ _ q558
     (@Money.payLeft 115792089237316195423570985008687907853269984665640564039457584007913129639936 _ _ _ q54 (@Money.payRight 115792089237316195423570985008687907853269984665640564039457584007913129639936 _ _ q532 q54
     (@Money.payRight 115792089237316195423570985008687907853269984665640564039457584007913129639936 q538 q519 _ q54 q530))) q524 :); have q560 := (Money.stepLL _ _ _ (Money.stepLL _ _ _ q546 q551) (Money.stepLL _ _ _ q557 q559) :);
     have q574 := (Money.stepTT _ _ _ (Money.payLt _ _ _ _ _ _ q568 q570 q525) (Money.payLt _ _ _ _ _ _ q570 q573 q526) :); have q581 := (Money.payLe _ _ _ _ _ _ (Money.payLeft _ _ _ q565 _ q576) (Money.payRight _ _ _ q580 _ q578) q527 :);
     have q596 := (fun (q529 : Money.scale 2 (Nat.cast m) < q58) => have q594 := (Money.stepTT _ _ _ (Money.payLt _ _ _ _ _ _ q585 q586 q529) (Money.payLt _ _ _ _ _ _ q587 q593 q528) :); have q595 := (Money.stepTT _ _ _ q574
     (Money.stepLT _ _ _ q581 q594) :); (Money.crash _ (Money.stepLT _ _ _ q560 q595) :) :); (Money.refuteLt _ _ q596 :)
   have q598 := Money.DB.mulScale 0 115792089237316195423570985008687907853269984665640564039457584007913129639935 (Nat.cast n)
   have q599 := Money.DB.mulScale 0 1267650600228229401496703205375 (Nat.cast n)
   have q600 := (by ring : (HDiv.hDiv (α := ℝ) (Nat.cast n) (Nat.cast (OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 100))) = HMul.hMul (α := ℝ) (Nat.cast n) (Nat.cast (OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 100)))⁻¹ :))
   have q601 := Money.NormLemma.co₂ HPow.hPow _ _ _ _ (Money.NormLemma.qp_nat 1) (Money.NormLemma.qp_nat 99)
   have q602 := Money.NormLemma.rpnat (Money.NormLemma.qp 1 0) 99
   have q603 := Money.NormLemma.qp_pow 1 0 100 1267650600228229401496703205375 0 rfl
   have q604 := Money.NormLemma.tr _ _ _ q601 (Money.NormLemma.tr _ _ _ q602 q603)
   have q605 := Money.NormLemma.tr _ _ _ (Money.Translate.rpowN (Nat.cast 2) 100) q604
   have q606 := Money.NormLemma.tr _ _ _ (Money.Translate.npow 2 100) q605
   have q607 := Money.NormLemma.qp_inv 1267650600228229401496703205375 0
   have q608 := Money.NormLemma.tr _ _ _ (Money.NormLemma.co Inv.inv _ _ q606) q607
   have q609 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.rr (Nat.cast n)) q608
   have q610 := Money.NormLemma.ticomm (Nat.cast n) (Money.NormLemma.qp 0 1267650600228229401496703205375)
   have q611 := Money.NormLemma.tr _ _ _ q600 (Money.NormLemma.tr _ _ _ q609 q610)
   have q612 := Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ q611
   have q613 := Money.NormLemma.tr _ _ _ (Money.Translate.ndiv n (2 ^ 100 :)) q612
   have q614 := Money.Translate.n_eq _ _ _ _ (Money.NormLemma.rr (Nat.cast m)) q613
   have q615 := Money.stepTL _ _ _ (Money.Translate.yes _ _ q261 hk) (Money.Translate.yes _ _ q503 le)
   have q616 := Money.Translate.unitP _ (@Money.Translate.zWhole _ q482 q501) q615
   have q617 := Money.protectCut _ q597 q598 q599 (Money.Translate.yes _ _ q614 hm) (Money.DB.floorA q54) Money.LogConst.lower Money.LogConst.upper q616 (Money.DB.floorB q58)
   have q620 := Money.payLeaf 327680000 61440000 (Real.log (Money.NormLemma.qp 12 0))
   have q621 := Money.payRight _ _ _ q17 _ (Money.payLeft _ _ _ q20 _ q620)
   let q622 := Money.scale 327680000 q6 + Money.scale 327680000 q7 + q13
   let q623 := Money.scale 16619148999876 1 + (Money.scale 23984795320000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1)) + q622
   have q624 := Money.payRight _ _ _ q623 _ (Money.payLeft _ _ _ q33 _ q621)
   let q625 := q623 + q34 + q63
   have q626 := Money.payScale 15000 4096 q625 (q623 + q378 + q63) (Real.log (Money.NormLemma.qp 12 0)) (Money.payLeft _ _ _ q63 _ q624)
   have q627 := Money.payLeaf 23984795320000 227370000 (Real.log (Money.NormLemma.qp 1 0))
   have q628 := Money.payLeft _ _ _ (Money.scale 389120000 (Real.log 1)) _ q627
   have q629 := Money.payRight _ _ _ (Money.scale 16619148999876 1) _ q628
   have q630 := Money.payLeft _ _ _ q34 _ (Money.payLeft _ _ _ q622 _ q629)
   have q631 := Money.payScale 15000 15158 q625 (Money.scale 16619148999876 1 + (Money.scale 23985022690000 (Real.log (Money.NormLemma.qp 1 0)) + Money.scale 389120000 (Real.log 1)) + q622 + q34 + q63) (Real.log (Money.NormLemma.qp 1 0))
     (Money.payLeft _ _ _ q63 _ q630)
   have q632 := Money.payLe _ _ _ _ _ _ q626 q631 (Money.LogConst.powBound 12 1 4096 15158 rfl)
   have q635 := fun (q1 : (¬4 * Nat.cast n / Nat.cast k * (4 * Nat.cast m / q4) ^ 13 * (q4 / Nat.cast m) ^ 16 ≤ 1 / 2 :)) => have q248 := (Money.Translate.no _ _ (Money.Translate.r_le _ _ _ _ q242 q247) q1 :);
     have q249 := (Money.stepLT _ _ _ (Money.relax _ _ (Money.NormLemma.qp_pos 0 1)) (Money.refuteLe _ _ q248) :); have q250 := (Money.payLe _ _ _ _ _ _ q213 (Money.payPlus _ _ _ _ _ _ q218 q221) (Money.weakenEq _ _
     (Money.DB.mulLogP _ _ q249)) :); have q264 := (Money.stepLL _ _ _ (Money.stepLL _ _ _ q194 q210) (Money.stepLL _ _ _ q250 q263) :); have q265 := (Money.stepLL _ _ _ (Money.stepLL _ _ _ q91 q136) (Money.stepLL _ _ _ q181 q264) :);
     have q280 := (Money.DB.mulLogP _ _ (Money.protectCut _ q279 q249) :); have q281 := (Money.payLe _ _ _ _ _ _ (@Money.payRight 20480000 _ q255 _ q47 (Money.payLeft _ _ _ q217 _ q220)) (Money.payPlus _ _ _ _ _ _ q270 q274)
     (Money.weakenEq _ _ q280) :); have q294 := (Money.protectCut _ q293 (Money.protectCut _ q279 q249) (Money.DB.evenNN q15 8) :); have q295 := (Money.payLe _ _ _ _ _ _ q274 q287 (Money.weakenEq _ _ (Money.DB.mulLogP _ _ q294)) :);
     have q318 := (Money.protectCut _ q314 q294 (Money.DB.mulNN _ _ q316 q317) :); have q319 := (Money.DB.mulLogP _ _ (Money.protectCut _ q308 q318) :); have q320 := (Money.payLe _ _ _ _ _ _ (Money.payLeft _ _ _ (q284 + q298 + q217) _ q297)
     (Money.payPlus _ _ _ _ _ _ q300 q303) (Money.weakenEq _ _ q319) :); have q321 := (Money.stepLL _ _ _ q281 (Money.stepLL _ _ _ q295 q320) :); have q342 := (Money.protectCut _ q337 q294 (Money.DB.Same.nn
     (Money.DB.oddSame q29 6) q341) :); have q343 := (Money.payLe _ _ _ _ _ _ q325 q331 (Money.weakenEq _ _ (Money.DB.mulLogP _ _ q342)) :); have q367 := (Money.protectCut _ q366 (Money.protectCut _ q279 q249) (Money.relax _ _ q294) :);
     have q370 := (Money.DB.mulLogP _ _ (Money.protectCut _ q360 q367 q369) :); have q371 := (Money.payLe _ _ _ _ _ _ q346 q354 (Money.weakenEq _ _ q370) :); have q386 := (Money.protectCut _ q385 (Money.protectCut _ q308 q318) :);
     have q387 := (Money.payLe _ _ _ _ _ _ q375 q380 (Money.weakenEq _ _ (Money.DB.mulLogP _ _ q386)) :); have q403 := (Money.protectCut _ q402 (Money.protectCut _ q360 q367 q369) :); have q404 := (Money.payLe _ _ _ _ _ _ q390
     (Money.payPlus _ _ _ _ _ _ q393 q397) (Money.weakenEq _ _ (Money.DB.mulLogP _ _ q403)) :); have q405 := (Money.stepLL _ _ _ (Money.stepLL _ _ _ q343 q371) (Money.stepLL _ _ _ q387 q404) :); have q429 := (Money.DB.Same.pos q422
     (Money.protectCut _ q428 q342 q316) :); have q430 := (Money.payLe _ _ _ _ _ _ q409 q421 (Money.weakenEq _ _ (Money.DB.mulLogP _ _ q429)) :); have q440 := (Money.DB.Same.pos q439 (Money.protectCut _ q428 q342 q316) :);
     have q441 := (Money.payLe _ _ _ _ _ _ q436 q438 (Money.flipEq _ _ (Money.DB.mulLogP _ _ q440)) :); have q467 := (Money.stepLT _ _ _ (Money.stepLL _ _ _ q430 q441) (Money.stepTT _ _ _ q455 q466) :); have q473 := (Money.DB.logPosLt _ _
     (Money.NormLemma.qp_pos 0 1) (Money.refuteLe _ _ q248) :); have q474 := (Money.payLt _ _ _ _ _ _ (Money.payRight _ _ _ q464 _ q470) q472 q473 :); have q506 := (Money.stepTL _ _ _ q474 (Money.payLe _ _ _ _ _ _ q476 q480 q505) :);
     have q618 := (Money.Bridge.cmpLe _ _ _ (Money.Bridge.right q58) _ (Money.scale 2 (Nat.cast m)) _ q517 q440 q617 :); have q619 := (Money.payLe _ _ _ _ _ _ q509 (Money.payPlus _ _ _ _ _ _ q514 q516) q618 :);
     have q633 := (Money.stepTL _ _ _ q506 (Money.stepLL _ _ _ q619 q632) :); have q634 := (Money.stepLT _ _ _ (Money.stepLL _ _ _ q321 q405) (Money.stepTT _ _ _ q467 q633) :); (Money.crash _ (Money.stepLT _ _ _ q265 q634) :)
   exact Classical.byContradiction q635)

private lemma dimBad_prob [Finite I] [Finite J] [Nonempty J] (hm : Nat.card J = children I)
    (s : Fin (sparse I)) :
    prob (dimBad (J := J) s) ≤ (1 / 2) ^ (s.val + 1) := by
  let k := s.val + 1
  have le : k ≤ sparse I := s.isLt
  apply le_trans _ (sparse_rate (Nat.card I) (Nat.card J) k hm (by omega) le)
  unfold dimBad
  apply le_trans (prob_ex_le _ (b := ((13 * k : ℝ) / (Nat.card J)) ^ (k * 16)) ?_)
  · rw [Nat.card_prod, Nat.cast_mul]
    gcongr
    · exact card_masks _ k (fun _ h => le_of_eq h) (by omega) (by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                   have q3 := Oom.fuse_right _ _ _ _ _ _ q2 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q4 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (sparse I)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                   have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                   have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                   have q8 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                   have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (sparse I)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                   have q11 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (Nat.card I / 2 ^ 256 :))
                                                                   have q12 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card I / 2 ^ 256)) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                     (Nat.card I)) Oom.dotZ)) :) (And.left (And.right q11))
                                                                   have q13 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (Nat.card I / 2 ^ 256) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                   have q15 := Oom.fuse_pos _ _ _ _ _ _ q14 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q12
                                                                   have q16 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (Nat.card I / 2 ^ 256) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L (sparse I)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                   have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                   have q19 := Oom.fuse_neg _ _ _ _ _ _ q18 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q15
                                                                   have q20 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (sparse I)) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                     (Nat.card I / 2 ^ 256)) Oom.dotZ))) :) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q19
                                                                   have q21 := Oom.fuse_pos _ _ _ _ _ _ q10 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q20)
                                                                   have q22 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl false false q21
                                                                   have q26 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                   have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                   have q31 := fun (q1 : Nat.lt (Nat.card I) k) => have q25 := (fun (q23 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L k) (Oom.dot
                                                                     (Int.negSucc 0) (Oom.L (Nat.card I)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q23) :);
                                                                     have q29 := (Oom.fuse_pos _ _ _ _ _ _ q28 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q25) :);
                                                                     (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L k) (Oom.dot (Int.ofNat 1) (Oom.L (sparse I)) Oom.dotZ)))) _
                                                                        (Oom.Laws.L_leRow _ _ le) q22 q29 :)
                                                                   exact Nat.le_of_not_gt q31))
    · have := card_masks (fun b : J → Prop => pop b ≤ 13 * k) (13 * k) (fun _ h => h)
        (by omega) (by (set_option backward.isDefEq.respectTransparency false in
                        let q3 := Oom.L (Nat.card I)
                        let q4 := Oom.dot (Int.negSucc 255) Oom.dotU (Oom.dot (Int.ofNat 1) q3 Oom.dotZ)
                        let q6 := Oom.dot (Int.negSucc 0) q3 Oom.dotZ
                        have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 152)
                        have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 104) (Int.negSucc 255) (Int.negSucc 0) rfl
                        have q15 := fun (q2 : Oom.Miss false q4 → False) (q5 : Oom.Miss true (Oom.dot (Int.ofNat 104) Oom.dotU q6) → False) => have q13 := (fun (q8 : Oom.Holds false q4) =>
                          have q12 := (Oom.fuse_pos _ _ _ _ _ _ q11 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q8 :); (q5 q12 :) :); (Oom.pivot _ _ (fun (q7 : Oom.Miss false q4) => q2 q7) q13 :)
                        let q18 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 256)) (Oom.dot (Int.ofNat 1) q3 Oom.dotZ)
                        have q23 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                        have q24 := Oom.fuse_left _ _ _ _ _ _ q23 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L (2 ^ 256) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.negSucc 255) (Int.negSucc 255) rfl
                        have q29 := fun (q16 : (Oom.Miss false (Oom.dot (Int.negSucc 255) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 256)) Oom.dotZ)) → False :)) (q17 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q18) → False)
                          (q19 : Oom.Miss false q4) => have q21 := (fun (q20 : (Oom.Miss false (Oom.dot (Int.negSucc 255) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 256)) Oom.dotZ)) :)) => q16 q20 :); have q28 := (fun
                          (q22 : (Oom.Holds false (Oom.dot (Int.negSucc 255) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 256)) Oom.dotZ)) :)) => have q27 := (Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl false _ q19 q22 :); (q17 q27 :) :);
                          (Oom.pivot _ _ q21 q28 :)
                        have q30 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ 256 :))
                        have q31 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                        have q32 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.V 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                        have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L (2 ^ 256) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.negSucc 255) (Int.ofNat 256) rfl
                        have q35 := Oom.fuse_cancel _ _ _ _ _ _ q23 (Oom.V 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 256) (Int.negSucc 255) (Int.ofNat 0) rfl
                        have q37 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 255) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 256) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 256)))
                        have q38 := Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl true _ Oom.miss_zero q37
                        have q39 := Oom.fuse_neg _ _ _ _ _ _ q34 rfl rfl rfl false false q38
                        have q40 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 256)) (Oom.dot (Int.negSucc 0) (Oom.V 256) Oom.dotZ))) :) _ q30 q39
                        let q42 := Oom.L (Nat.card I / 2 ^ 256)
                        let q43 := Oom.dot (Int.ofNat 1) q42 Oom.dotZ
                        let q44 := Oom.dot (Int.ofNat 0) Oom.dotU q43
                        have q49 := Oom.fuse_left _ _ _ _ _ _ q24 (Oom.L (2 ^ 256) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                        have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q42 (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                        have q53 := Oom.fuse_cancel _ _ _ _ _ _ q23 q42 (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                        have q58 := fun (q41 : Oom.Miss false q44 → False) (q45 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 q18)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                          (Int.negSucc 0) q42 Oom.dotZ)) → False) (q46 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q18)) => have q56 := (fun (q48 : Oom.Holds false q44) => have q52 := (Oom.fuse_pos _ _ _ _ _ _ q51 (@Eq.refl Bool true)
                          (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q46 q48 :); have q55 := (Oom.fuse_pos _ _ _ _ _ _ q54 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                          (Int.negSucc 0) rfl) q48 :); (q45 q52 q55 :) :); (Oom.pivot _ _ (fun (q47 : Oom.Miss false q44) => q41 q47) q56 :)
                        let q60 := Oom.L (sparse I)
                        let q61 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q60 q43)
                        have q66 := Oom.fuse_right _ _ _ _ _ _ q23 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 q60 (Int.ofNat 1) (Int.negSucc 0) rfl
                        have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                        have q72 := fun (q59 : Oom.Miss false q61 → False) (q62 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q60 Oom.dotZ)) → False) (q63 : Oom.Miss false q44) => have q70 := (fun
                          (q65 : Oom.Holds false q61) => have q69 := (Oom.fuse_pos _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q63 q65 :); (q62 q69 :) :);
                          (Oom.pivot _ _ (fun (q64 : Oom.Miss false q61) => q59 q64) q70 :)
                        have q73 := And.right (Oom.Laws.L_ltRow _ _ (@Oom.fin_lt (sparse I) s))
                        have q74 := Oom.combine _ _ _ q72 (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q73
                        have q78 := fun (q75 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 q18))) (q76 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 Oom.dotZ))) => And.left
                          (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q42 _ q18 _ (@Oom.Order.step _ _ q3 _ _ _ rfl) rfl) q75) q76
                        have q79 := Oom.combine _ _ _ q29 q40 (Oom.combine _ _ _ q58 q74 q78)
                        let q82 := Oom.dot (Int.ofNat 100) Oom.dotU q6
                        let q83 := Oom.dot (Int.ofNat 1) (Oom.L 13) q6
                        let q84 := Oom.dot (Int.ofNat 100) Oom.dotU q83
                        have q90 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 151)
                        have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 (Oom.L 13) (Int.ofNat 1) (Int.negSucc 0) rfl
                        have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.negSucc 154) (Int.ofNat 4) (Int.negSucc 0) rfl
                        have q94 := Oom.fuse_left _ _ _ _ _ _ q23 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                        have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 (Oom.L 13) (Int.ofNat 1) (Int.negSucc 0) rfl
                        have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 100) (Int.ofNat 4) (Int.ofNat 104) rfl
                        have q99 := fun (q80 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 13) Oom.dotZ)) → False) (q81 : Oom.Miss true q82 → Oom.Miss true (Oom.dot (Int.negSucc 154) Oom.dotU (Oom.dot
                          (Int.ofNat 1) (Oom.L 13) Oom.dotZ)) → Oom.Miss true q84 → False) (q85 : Oom.Miss true (Oom.dot (Int.ofNat 104) Oom.dotU q6)) => have q87 := (fun (q86 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
                          (Int.negSucc 0) (Oom.L 13) Oom.dotZ))) => q80 q86 :); have q89 := (Oom.weaken true true (Int.ofNat 100) (Int.ofNat 104) q6 rfl q85 :); have q98 := (fun (q88 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU
                          (Oom.dot (Int.negSucc 0) (Oom.L 13) Oom.dotZ))) => have q93 := (Oom.fuse_pos _ _ _ _ _ _ q92 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q88 :);
                          have q97 := (Oom.fuse_pos _ _ _ _ _ _ q96 rfl rfl rfl true _ q85 q88 :); (q81 q89 q93 q97 :) :); (Oom.pivot _ _ q87 q98 :)
                        have q100 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 13) 4 (@Eq.refl Bool true)
                        have q109 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.L 13) (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 (Oom.L (2 ^ 256) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 101) (Int.negSucc 255) (Int.negSucc 154) rfl
                        have q114 := fun (q101 : (Oom.Miss false (Oom.dot (Int.negSucc 255) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 256)) Oom.dotZ)) → False :)) (q102 : (Oom.Miss true q82 → Oom.Miss true (Oom.dot
                          (Int.ofNat 101) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 256)) (Oom.dot (Int.ofNat 1) (Oom.L 13) Oom.dotZ))) → Oom.Miss true q84 → False :)) (q103 : Oom.Miss true q82) (q104 : Oom.Miss true (Oom.dot
                          (Int.negSucc 154) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 13) Oom.dotZ))) (q105 : Oom.Miss true q84) => have q107 := (fun (q106 : (Oom.Miss false (Oom.dot (Int.negSucc 255) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                          (2 ^ 256)) Oom.dotZ)) :)) => q101 q106 :); have q113 := (fun (q108 : (Oom.Holds false (Oom.dot (Int.negSucc 255) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 256)) Oom.dotZ)) :)) =>
                          have q112 := (Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q104 q108 :); (q102 q103 q112 q105 :) :); (Oom.pivot _ _ q107 q113 :)
                        let q116 := Oom.dot (Int.ofNat 101) Oom.dotU (Oom.dot (Int.ofNat 1) q42 q83)
                        have q124 := Oom.fuse_cancel _ _ _ _ _ _ q23 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                        have q125 := Oom.fuse_right _ _ _ _ _ _ q124 (Oom.L 13) (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q126 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.L (2 ^ 256) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                        have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 q42 (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.ofNat 101) (Int.ofNat 101) rfl
                        have q130 := Oom.fuse_right _ _ _ _ _ _ q23 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                        have q131 := Oom.fuse_right _ _ _ _ _ _ q130 (Oom.L 13) (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 q42 (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.negSucc 0) (Int.ofNat 101) (Int.ofNat 100) rfl
                        have q136 := fun (q115 : Oom.Miss true q116 → Oom.Miss true q82 → False) (q117 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 q18)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                          (Oom.dot (Int.negSucc 0) q42 Oom.dotZ)) → False) (q118 : Oom.Miss true q82) (q119 : (Oom.Miss true (Oom.dot (Int.ofNat 101) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 256)) (Oom.dot (Int.ofNat 1)
                          (Oom.L 13) Oom.dotZ))) :)) (q120 : Oom.Miss true q84) => have q122 := (fun (q121 : Oom.Miss true q116) => q115 q121 q118 :); have q135 := (fun (q123 : Oom.Holds true q116) =>
                          have q129 := (Oom.fuse_pos _ _ _ _ _ _ q128 rfl rfl rfl false _ q119 q123 :); have q134 := (Oom.fuse_pos _ _ _ _ _ _ q133 rfl rfl rfl false _ q120 q123 :); (q117 q129 q134 :) :); (Oom.pivot _ _ q122 q135 :)
                        have q143 := Oom.fuse_left _ _ _ _ _ _ q94 (Oom.L 13) (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q144 := Oom.fuse_right _ _ _ _ _ _ q143 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 q60 (Int.ofNat 1) (Int.negSucc 0) rfl
                        have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 101) (Int.ofNat 0) (Int.ofNat 101) (@Eq.refl ℤ (Int.ofNat 101))
                        have q150 := fun (q137 : Oom.Miss false q61 → False) (q138 : Oom.Miss true (Oom.dot (Int.ofNat 101) Oom.dotU (Oom.dot (Int.ofNat 1) q60 q83)) → Oom.Miss true q82 → False) (q139 : Oom.Miss true q116)
                          (q140 : Oom.Miss true q82) => have q148 := (fun (q142 : Oom.Holds false q61) => have q147 := (Oom.fuse_pos _ _ _ _ _ _ q146 rfl rfl rfl true _ q139 q142 :); (q138 q147 q140 :) :);
                          (Oom.pivot _ _ (fun (q141 : Oom.Miss false q61) => q137 q141) q148 :)
                        let q152 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L k) (Oom.dot (Int.ofNat 1) q60 Oom.dotZ))
                        have q158 := Oom.fuse_right _ _ _ _ _ _ q143 q60 (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 (Oom.L k) (Int.ofNat 1) (Int.negSucc 0) rfl
                        have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 101) (Int.ofNat 0) (Int.ofNat 101) (@Eq.refl ℤ (Int.ofNat 101))
                        have q164 := fun (q151 : Oom.Miss false q152 → False) (q153 : Oom.Miss true (Oom.dot (Int.ofNat 101) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L k) q83)) → Oom.Miss true q82 → False) (q154 : Oom.Miss true (Oom.dot
                          (Int.ofNat 101) Oom.dotU (Oom.dot (Int.ofNat 1) q60 q83))) (q155 : Oom.Miss true q82) => have q162 := (fun (q157 : Oom.Holds false q152) => have q161 := (Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true)
                          (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q154 q157 :); (q153 q161 q155 :) :); (Oom.pivot _ _ (fun (q156 : Oom.Miss false q152) => q151 q156) q162 :)
                        let q166 := Oom.L (13 * k)
                        let q167 := Oom.dot (Int.ofNat 101) Oom.dotU (Oom.dot (Int.ofNat 1) q166 q6)
                        have q173 := Oom.fuse_left _ _ _ _ _ _ q130 (Oom.L 13) (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q174 := Oom.fuse_left _ _ _ _ _ _ q173 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q175 := Oom.fuse_cancel _ _ _ _ _ _ q174 q166 (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.ofNat 0) (Int.ofNat 101) (Int.ofNat 101) (@Eq.refl ℤ (Int.ofNat 101))
                        have q181 := fun (q165 : Oom.Miss true q167 → False) (q168 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q166 (Oom.dot (Int.ofNat 1) (Oom.L k) (Oom.dot (Int.ofNat 1)
                          (Oom.L 13) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q166 Oom.dotZ)) → False) (q169 : Oom.Miss true (Oom.dot (Int.ofNat 101) Oom.dotU (Oom.dot (Int.ofNat 1)
                          (Oom.L k) q83))) (q170 : Oom.Miss true q82) => have q179 := (fun (q172 : Oom.Holds true q167) => have q177 := (Oom.fuse_pos _ _ _ _ _ _ q176 rfl rfl rfl false _ q169 q172 :); (q168 q177
                          (@Oom.fuse_pos _ _ _ _ q167 q82 (@Oom.fuse_both _ _ _ _ _ q6 (@Oom.fuse_cancel _ _ _ _ q6 q6 q130 q166 _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q170 q172) :) :);
                          (Oom.pivot _ _ (fun (q171 : Oom.Miss true q167) => q165 q171) q179 :)
                        have q185 := Oom.fuse_right _ _ _ _ _ _ q31 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q186 := Oom.fuse_left _ _ _ _ _ _ q185 (Oom.L (Nat.card J)) (Int.negSucc 0) (Int.negSucc 0) rfl
                        have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 q166 (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.ofNat 101) (Int.negSucc 100) (@Eq.refl ℤ (Int.negSucc 100))
                        let q190 := Oom.L (children I)
                        have q192 := fun (q189 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card J)) (Oom.dot (Int.negSucc 0) q190 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                          (Oom.eq_bwd _ _ hm)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q190 _ _ _ rfl) q189)
                        let q194 := Oom.L (Nat.card I / 2 ^ 100)
                        have q196 := fun (q193 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q190 (Oom.dot (Int.negSucc 0) q194 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
                          (@Oom.Order.step _ _ q194 q190 _ _ rfl) q193)
                        have q200 := fun (q197 : (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q194 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 100)) q6))) :)) (q198 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                          (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) Oom.dotZ)) :)) => And.left (@Oom.Laws.L_div_lo _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q194 _ _ _ (@Oom.Order.step _ _ q3 _ _ q6 rfl) rfl) q197) q198
                        have q201 := Oom.fuse_cancel _ _ _ _ _ _ q31 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                        have q202 := Oom.fuse_left _ _ _ _ _ _ q201 (Oom.L (2 ^ 100) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q194 (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 1) (Int.ofNat 101) (Int.negSucc 99) (@Eq.refl ℤ (Int.negSucc 99))
                        have q205 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ 100 :))
                        have q206 := Oom.fuse_cancel _ _ _ _ _ _ q23 (Oom.V 100) (Int.ofNat 1) (Int.negSucc 0) rfl
                        have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.negSucc 99) (Int.ofNat 100) (Int.ofNat 0) rfl
                        have q208 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 100) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 100) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 100)))
                        have q209 := Oom.fuse_pos _ _ _ _ _ _ q207 rfl rfl rfl true _ Oom.miss_zero q208
                        have q210 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.V 100) (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 (Oom.L (2 ^ 100) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                        have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 100) (Int.negSucc 99) rfl
                        have q213 := Oom.fuse_neg _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q209
                        have q214 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) (Oom.dot (Int.ofNat 1) (Oom.V 100) Oom.dotZ))) :) _ q205 q213
                        have q215 := Oom.fuse_cancel _ _ _ _ _ _ q23 (Oom.L (2 ^ 100) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                        have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.negSucc 99) (Int.ofNat 100) (Int.ofNat 0) rfl
                        have q217 := Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q214)
                        have q218 := Oom.fuse_neg _ _ _ _ _ _ q204 rfl rfl rfl false false q217
                        have q219 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ 100 :))
                        have q220 := Oom.fuse_cancel _ _ _ _ _ _ q23 (Oom.V 100) (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 100) (Int.negSucc 99) (Int.ofNat 0) rfl
                        have q222 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 99) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 100) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 100)))
                        have q223 := Oom.fuse_pos _ _ _ _ _ _ q221 rfl rfl rfl true _ Oom.miss_zero q222
                        have q224 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.V 100) (Int.negSucc 0) (Int.negSucc 0) rfl
                        have q225 := Oom.fuse_cancel _ _ _ _ _ _ q224 (Oom.L (2 ^ 100) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.ofNat 0) (Int.negSucc 99) (Int.ofNat 100) rfl
                        have q227 := Oom.fuse_neg _ _ _ _ _ _ q226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q223
                        have q228 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 100)) (Oom.dot (Int.negSucc 0) (Oom.V 100) Oom.dotZ))) :) _ q219 q227
                        have q229 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 101)
                        have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 (Oom.L (2 ^ 100) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.negSucc 0) (Int.negSucc 99) (Int.negSucc 0) rfl
                        have q232 := Oom.fuse_pos _ _ _ _ _ _ q231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q228)
                        have q233 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 101) Oom.dotU (Oom.dot (Int.ofNat 1) q194 q6))) _ q232
                        have q234 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q200 q218 q233)
                        have q235 := Oom.fuse_cancel _ _ _ _ _ _ q124 q194 (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.negSucc 100) (Int.ofNat 101) (Int.ofNat 0) rfl
                        have q237 := Oom.fuse_pos _ _ _ _ _ _ q236 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q234
                        have q238 := Oom.fuse_left _ _ _ _ _ _ q185 q194 (Int.negSucc 0) (Int.negSucc 0) rfl
                        have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 q190 (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 0) (Int.ofNat 101) (Int.negSucc 100) (@Eq.refl ℤ (Int.negSucc 100))
                        have q241 := Oom.fuse_neg _ _ _ _ _ _ q240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q237
                        have q242 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q196 q241)
                        have q243 := Oom.fuse_cancel _ _ _ _ _ _ q124 q190 (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.negSucc 100) (Int.ofNat 101) (Int.ofNat 0) rfl
                        have q245 := Oom.fuse_pos _ _ _ _ _ _ q244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q242
                        have q246 := Oom.fuse_left _ _ _ _ _ _ q185 q190 (Int.negSucc 0) (Int.negSucc 0) rfl
                        have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 (Oom.L (Nat.card J)) (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 101) (Int.negSucc 100) (@Eq.refl ℤ (Int.negSucc 100))
                        have q249 := Oom.fuse_neg _ _ _ _ _ _ q248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q245
                        have q250 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q192 q249)
                        have q251 := Oom.fuse_cancel _ _ _ _ _ _ q124 (Oom.L (Nat.card J)) (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.negSucc 100) (Int.ofNat 101) (Int.ofNat 0) rfl
                        have q253 := Oom.fuse_pos _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q250
                        have q254 := Oom.fuse_neg _ _ _ _ _ _ q188 rfl rfl rfl true true q253
                        have q258 := fun (q255 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q166 (Oom.dot (Int.ofNat 1) (Oom.L k) (Oom.dot (Int.ofNat 1) (Oom.L 13) Oom.dotZ))))) (q256 : Oom.Miss false (Oom.dot
                          (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q166 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (13 * k))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q166 _ _ _
                          (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q255) q256
                        have q264 := fun (q1 : Nat.lt (Nat.card J) (13 * k)) => have q184 := (fun (q182 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q166 (Oom.dot (Int.negSucc 0) (Oom.L
                          (Nat.card J)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q166 _ _ rfl) q182) :); have q259 := (Oom.combine _ _ _ q181
                          (Oom.FM.Forward.lift1 _ _ q184 q254) q258 :); have q260 := (Oom.combine _ _ _ q164 (Oom.Laws.L_leRow _ _ le) q259 :); have q261 := (Oom.combine _ _ _ q150 (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q260 :);
                          have q262 := (Oom.combine _ _ _ q114 q40 (Oom.combine _ _ _ q136 q261 q78) :); (Oom.combine _ _ _ q15 q79 (Oom.combine _ _ _ q99 q100 q262) :)
                        exact Nat.le_of_not_gt q264))
      push_cast at this
      exact this
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    dsimp
    rw [prob_cut (fun e : I × Fin 16 => a e.1) b, pop_lift, ha, Nat.card_fin]
    unfold prob
    gcongr
    exact_mod_cast hb

lemma fan_exists [Finite I] [Finite J] [Nonempty J] (hm : Nat.card J = children I) :
    ∃ f, @Fan I J f := by
  have h : prob (fun f => ∃ s, @dimBad I J s f) < 1 := by
    refine lt_of_le_of_lt ((prob_ex _).trans (Finset.sum_le_sum (fun s _ => dimBad_prob hm s))) ?_
    rw [Fin.sum_univ_eq_sum_range (f := fun k => (1 / 2 : ℝ) ^ (k + 1))]
    simp_rw [pow_succ]
    rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := HPow.hPow (β := ℝ) (Money.NormLemma.qp (nat_lit 0) (nat_lit 1)) (Nat.cast (sparse I))
     have q4 := Money.payLeft _ _ _ (Money.scale (nat_lit 1) q3) _ (Money.payLeaf 1 1 1)
     let q5 := q3 + -OfNat.ofNat (nat_lit 1)
     let q6 := Money.scale (nat_lit 1) q5
     let q7 := -q5
     let q8 := Money.scale (nat_lit 1) q7
     let q9 := q6 + q8
     let q10 := Money.scale (nat_lit 1) (-OfNat.ofNat (nat_lit 1)) + q9
     have q11 := Money.payNeg _ _ _ _ (Money.payLeft _ _ _ q10 _ q4)
     have q12 := Money.payLe _ _ _ _ _ _ q11 (@Money.payRight 1 q10 _ _ _ (@Money.payLeft 1 _ _ q9 _ (@Money.payLeaf 1 1 _))) (Money.flipEq _ _ (Money.NormLemma.rr (-1)))
     have q13 := Money.payRight _ _ _ (Money.scale 2 1) _ (Money.payLeaf 0 1 q3)
     have q14 := Money.payLeft _ _ _ q9 _ (Money.payLeaf 1 1 (-1))
     have q15 := Money.payRight 1 q10 (Money.scale 2 (-1) + q9) (Money.scale (nat_lit 2) (OfNat.ofNat (nat_lit 1)) + Money.scale (nat_lit 1) q3) (-1) q14
     have q16 := Money.payPlus _ _ _ _ _ _ (Money.payLeft _ _ _ q10 _ q13) q15
     have q17 := Money.payLeft 1 q6 (Money.scale (nat_lit 2) q5) q8 q5 (Money.payLeaf 1 1 q5)
     let q18 := Money.scale (nat_lit 0) q3
     let q19 := Money.scale (nat_lit 2) (OfNat.ofNat (nat_lit 1)) + q18
     have q20 := Money.payRight _ _ _ q19 _ (Money.payRight _ _ _ (Money.scale 1 (-1)) _ q17)
     have q21 := Money.payLe _ _ _ _ _ _ q16 q20 (Money.flipEq _ _ (Money.NormLemma.rr q5))
     let q22 := Money.scale (nat_lit 0) q7
     have q23 := Money.payRight 1 q22 q8 (Money.scale (nat_lit 2) q5) q7 (Money.payLeaf 0 1 q7)
     have q24 := Money.payRight _ _ _ q19 _ (Money.payRight _ _ _ (Money.scale 1 (-1)) _ q23)
     have q25 := Money.payRight _ _ _ (Money.scale 1 (-1)) _ (Money.payLeft _ _ _ q22 _ (Money.payLeaf 1 1 q5))
     have q26 := Money.payNeg _ _ _ _ (Money.payRight _ _ _ q19 _ q25)
     have q27 := Money.payLe _ _ _ _ _ _ q24 q26 (Money.weakenEq _ _ (Money.NormLemma.rr q7))
     have q28 := Money.NormLemma.co Inv.inv _ _ (Money.NormLemma.qp_nat 1)
     have q29 := Money.NormLemma.tr _ _ _ q28 (Money.NormLemma.qp_inv 1 0)
     have q30 := Money.NormLemma.co₂ HMul.hMul _ _ _ _ (Money.NormLemma.rr 1) q29
     have q31 := Money.NormLemma.tr _ _ _ q30 (Money.NormLemma.ti1' (Money.NormLemma.qp 0 1))
     have q32 := Money.NormLemma.tr _ _ _ (Money.Translate.rdiv 1 2) q31
     have q33 := Money.NormLemma.co₂ HPow.hPow _ _ _ _ q32 (Money.NormLemma.rr (Nat.cast (sparse I)))
     have q34 := Money.NormLemma.tr _ _ _ (Money.Translate.rpowN (1 / 2) (sparse I)) q33
     have q35 := Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q34 (Money.NormLemma.rr (-1))
     have q36 := Money.NormLemma.tr _ _ _ (@Money.Translate.rsub _ _) q35
     have q37 := Money.NormLemma.tr _ _ _ (Money.Translate.rsub (1 / 2) 1) (@Money.NormLemma.tr _ _ _ (@Money.NormLemma.co₂ _ _ _ _ _ q32 (Money.NormLemma.rr (-1))) (@Money.NormLemma.plsub' _ _ _ (@Money.NormLemma.qp_add 0 1 0 1 0 0 rfl)))
     have q38 := Money.NormLemma.co Neg.neg _ _ (Money.NormLemma.qp_inv 0 1)
     have q39 := Money.NormLemma.tr _ _ _ (Money.NormLemma.ivneg (Money.NormLemma.qp 0 1)) q38
     have q40 := Money.NormLemma.tr _ _ _ (Money.NormLemma.co Inv.inv _ _ q37) q39
     have q41 := Money.NormLemma.tr _ _ _ (Money.NormLemma.co₂ HMul.hMul _ _ _ _ q36 q40) (@Money.NormLemma.tr _ _ _ (@Money.NormLemma.tineg' q5 _) (@Money.NormLemma.co _ _ _ (@Money.NormLemma.ticomm q5 _)))
     have q42 := Money.NormLemma.tr _ _ _ (@Money.Translate.rdiv _ _) q41
     have q43 := Money.NormLemma.tiass (Money.NormLemma.qp 1 0) q5 (Money.NormLemma.qp 0 1)
     have q44 := Money.NormLemma.tiass' (Money.NormLemma.qp 1 0) (Money.NormLemma.qp 0 1) q5
     have q45 := Money.NormLemma.co₂ HMul.hMul (Money.NormLemma.qp 1 0 * Money.NormLemma.qp 0 1) 1 q5 q5 (Money.NormLemma.qp_mul 1 0 0 1 0 0 rfl) (Money.NormLemma.rr q5)
     have q46 := Money.NormLemma.tr (Money.NormLemma.qp 1 0 * Money.NormLemma.qp 0 1 * q5) (1 * q5) q5 q45 (Money.NormLemma.ti1' q5)
     have q47 := Money.NormLemma.tr _ _ _ (@Money.NormLemma.co₂ _ _ _ _ _ (@Money.NormLemma.rr _) (@Money.NormLemma.ticomm q5 _)) (Money.NormLemma.tr _ _ _ q44 q46)
     have q48 := Money.NormLemma.co Neg.neg _ _ (Money.NormLemma.tr _ _ _ q43 q47)
     have q49 := Money.NormLemma.tr _ _ _ (@Money.NormLemma.tineg _ _) q48
     have q50 := Money.NormLemma.tr _ _ _ (Money.NormLemma.co₂ HMul.hMul _ _ _ _ q42 q32) q49
     have q51 := Money.Translate.r_lt _ _ _ _ q50 (Money.NormLemma.rr 1)
     have q53 := Money.payLeft 1 (Money.scale (nat_lit 1) (OfNat.ofNat (nat_lit 1)) + q18) q19 (Money.scale (nat_lit 1) (-OfNat.ofNat (nat_lit 1)) + (q6 + q22)) 1 (Money.payLeft _ _ _ q18 _ (Money.payLeaf 1 1 1))
     have q54 := Money.payRight 1 (q6 + q22) q9 (Money.scale 1 (-1)) q7 (Money.payRight _ _ _ q6 _ (Money.payLeaf 0 1 q7))
     have q55 := Money.payRight _ _ _ (Money.scale (nat_lit 1) (OfNat.ofNat (nat_lit 1)) + q18) _ q54
     have q58 := fun (q1 : (@Not (@LT.lt ℝ _ (((1 / 2) ^ sparse I - 1) / (1 / 2 - 1) * (1 / 2)) 1) :)) => have q52 := (Money.refuteLt _ _ (Money.Translate.no _ _ q51 q1) :); have q56 := (Money.stepLT _ _ _
       (Money.payLe _ _ _ _ _ _ q53 q55 q52) (@Money.payLt 0 _ _ _ _ q3 (@Money.payZero 1 _) (@Money.payLeft 1 _ _ q10 q3 (@Money.payRight 1 q18 _ _ q3 (Money.payLeaf 0 1 q3))) (@Money.DB.rpPos _ _ (@Money.NormLemma.qp_pos 0 1))) :);
       have q57 := (Money.stepLT _ _ _ (Money.stepLL _ _ _ q12 q21) (Money.stepLT _ _ _ q27 q56) :); (Money.crash _ q57 :)
     exact Classical.byContradiction q58)
  obtain ⟨f, hf⟩ := prob_lt h
  refine ⟨f, fun a ha => ?_⟩
  by_contra! bad
  let s : Fin (sparse I) := ⟨pop a - 1, by omega⟩
  have hs : pop a = s.val + 1 := by dsimp [s]; omega
  apply hf
  exact ⟨s, (⟨a, hs⟩, ⟨hits f (fun e => a e.1), by rw [← hs]; exact bad.le⟩),
    fun e h => ⟨e, rfl, h⟩⟩

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
