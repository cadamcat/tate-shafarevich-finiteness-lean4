-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.ActData
public import OAI.NumberTheory.ShaAV.SF.Switches
public import OAI.NumberTheory.ShaAV.SF.Assembly.Trial
public import OAI.NumberTheory.ShaAV.SF.Assembly.Event

/- Modified from ShaFiniteness.Assembly.Experiment; see also credits in ShaFiniteness. -/

/-!
# An experiment

The layout, offsets and edge determine the readings and two horizontal
tests for each packet. By preparation we can choose a single switch per
packet realizing both, with the assigned gate belonging to the corresponding
move set on every embedding in the event.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR Terminal

variable {u : ParamV} {a : ActDataV u} {n k : ℕ}

/-- Prepared batch experiment: layout with balanced tags, equipped
with switches realizing the required pair of moves at each step. -/
structure ExperimentV (a : ActDataV u) (n k : ℕ) where
  dim : DimensionsV u n k
  l : LayoutV u (WordV u n k)
  q : a.arena.Offsets
  τ : Fin k → u.Γ
  e : Fin u.d → ℤ
  balanced (v) : Balanced (tagsV (q v) e ∘ l.mark)
  switch (i : Step n k) : SwitchV a.arena (WordV u n k)
  ev (i : Step n k) (b : Bool) : Finset (FinEmb a.K a.arena.p)
  sh (i : Step n k) (b : Bool) : FinEmb a.K a.arena.p → WordV u n k → u.Γ
  realizes (i b) :
    (switch i).Realizes (ev i b) (sh i b) (fun v => tagsV (q v) e)
  allowed (i b w) : l.shift (sh i b w) ∈ movesV l τ i b

namespace ExperimentV
variable (x : ExperimentV a n k)

def read (v) := tagsV (n := n) (k := k) (x.q v) x.e

def moves : Moves n k := Assembly.movesV x.l x.τ

def event (i : Step n k) (b : Bool) : EventV u a.script a.arena.p where
  ev := x.ev i b
  gate w := x.l.shift (x.sh i b w)
  mass := by
    rw [← a.script.card_finEmb a.arena.p, ← Nat.card_eq_fintype_card]
    exact (x.realizes i b).mass

include x in
lemma entropy :
    u.h ≤ Real.log (Nat.card (TagsV u n k)) ∧
    Real.log (Nat.card (TagsV u n k)) ≤ u.L ^ (0.001 : ℝ) * u.h := by
  rw [TagsV, Nat.card_fun, Nat.cast_pow, Real.log_pow, ← ParamV.g, Step, Nat.card_prod,
    Nat.card_fin, Nat.card_fin, Nat.cast_mul, x.dim.blocks, x.dim.digits]
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 : ℝ := Nat.cast u.Y
                      let q3 : ℝ := Nat.cast (ParamV.steps u)
                      have q4 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.base.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q5 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                      have q6 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q4 q5)
                      let q7 := Real.log (Nat.cast (Param.r u.base))
                      have q8 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.base.t)
                      have q9 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))) _ q8
                      have q10 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q7) _ q9
                      have q11 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))
                      have q12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.base.t)) _ q11
                      have q13 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q7) _ q12
                      have q14 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                      have q15 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                      have q16 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                        (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr _)))
                      have q17 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q15 q16) (Param.r_eq u.base)
                      have q18 := HeckeWeil.Money.DB.logPosLe _ _ q14 (HeckeWeil.Money.flipEq _ _ q17)
                      have q19 := HeckeWeil.Money.payLe _ _ _ _ _ _ q13 (@HeckeWeil.Money.payLeft 1 _ _ _ q7 (@HeckeWeil.Money.payLeaf 1 1 q7)) q18
                      have q20 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q10 q13 q6) q19
                      let q22 := q3 * q7
                      have q27 := fun (q21 : q22 ≤ 0) (q23 : 0 < q3) => have q26 := (fun (q24 : 0 < q7) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q23 q24) q21 :); (HeckeWeil.Money.refuteLt _ _ q26 :)
                      let q29 := q3 * q2 ^ 40
                      let q30 := Real.log q29
                      let q31 := Real.log q3
                      let q32 := Real.log (q2 ^ 40)
                      let q36 := Real.log q2
                      let q42 := ParamV.g u * q29
                      have q47 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q32) _ (HeckeWeil.Money.payLeaf 0 40 q36)
                      have q48 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ q47
                      have q49 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2772800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 40
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q48
                      let q50 := HeckeWeil.Money.scale 1 q30
                      let q51 := Real.log q42
                      let q52 := HeckeWeil.Money.scale 1 q51
                      let q53 := q50 + (HeckeWeil.Money.scale 2 q31 + q52)
                      let q54 := Real.log q7
                      let q55 := HeckeWeil.Money.scale 1 (Real.log (ParamV.g u)) + HeckeWeil.Money.scale 1 q54
                      let q56 := Real.log q22
                      let q57 := HeckeWeil.Money.scale 1 q56
                      let q58 := HeckeWeil.Money.scale 40 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q57
                      let q59 := q53 + (q55 + q58)
                      let q60 := HeckeWeil.Money.scale 1 q32 + HeckeWeil.Money.scale 0 q36
                      let q61 := HeckeWeil.Money.scale 2772800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 40
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 2 (Real.log 1) + q60)
                      let q62 := HeckeWeil.Money.scale 2772800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 40
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 2 (Real.log 1) + (HeckeWeil.Money.scale 1 q32 + HeckeWeil.Money.scale 40 q36))
                      have q63 := HeckeWeil.Money.payScale 1 40 (q61 + q59) (q62 + q59) q36 (HeckeWeil.Money.payLeft _ _ _ q59 _ q49)
                      have q64 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q36) _ (HeckeWeil.Money.payLeaf 1 1 q32)
                      have q65 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ q64
                      have q66 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2772800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 40
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q65
                      let q68 := HeckeWeil.Money.scale 2 (Real.log 1) + (HeckeWeil.Money.scale 2 q32 + HeckeWeil.Money.scale 0 q36)
                      have q69 := HeckeWeil.Money.payLeaf 2772400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                      have q70 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q69
                      have q71 := HeckeWeil.Money.payLeft _ _ _ q59 _ (HeckeWeil.Money.payLeft _ _ _ q68 _ q70)
                      let q72 := HeckeWeil.Money.scale 2772400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 40
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q68
                      let q73 := q72 + q59
                      have q74 := HeckeWeil.Money.payScale 40 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q73
                        (HeckeWeil.Money.scale 2772800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 40
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q68 + q59) 1 q71
                      have q75 := HeckeWeil.Money.payLeaf 40 40 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                      have q76 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ q75
                      have q77 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2772400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ q76
                      have q78 := HeckeWeil.Money.payLeft _ _ _ q59 _ (HeckeWeil.Money.payLeft _ _ _ q68 _ q77)
                      have q79 := HeckeWeil.Money.payScale 40 1 q73 (HeckeWeil.Money.scale 2772400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 80
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q68 + q59) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q78
                      have q81 := HeckeWeil.Money.payRight _ _ _ q53 _ (@HeckeWeil.Money.payRight 40 q58 _ q55 _ (@HeckeWeil.Money.payLeft 40 _ _ q57 _ (@HeckeWeil.Money.payLeaf 40 40 _)))
                      let q84 := HeckeWeil.Money.scale 80 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q57
                      let q85 := q55 + q84
                      let q86 := q53 + q85
                      have q87 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q32 + HeckeWeil.Money.scale 0 q36) _ (HeckeWeil.Money.payLeaf 2 2 (Real.log 1))
                      have q88 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2772400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 40
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q87
                      have q90 := HeckeWeil.Money.payLeft _ _ _ q85 _ (@HeckeWeil.Money.payRight 1 _ _ q50 q31 (@HeckeWeil.Money.payLeft 1 _ _ q52 q31 (@HeckeWeil.Money.payLeaf 1 1 q31)))
                      let q91 := HeckeWeil.Money.scale 4 (Real.log 1) + q60
                      let q92 := HeckeWeil.Money.scale 2772400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 40
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q91
                      have q93 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q92 _ q90) (@HeckeWeil.Money.payLeft 1 q92 _ q86 q32 (@HeckeWeil.Money.payRight 1 q91 _ _ q32
                        (@HeckeWeil.Money.payRight 1 q60 _ _ q32 q64)))
                      have q94 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q31 + q52) _ (HeckeWeil.Money.payLeaf 1 1 q30)
                      have q95 := HeckeWeil.Money.payRight _ _ _ q92 _ (HeckeWeil.Money.payLeft _ _ _ q85 _ q94)
                      let q97 := HeckeWeil.Money.scale 1 (Real.log (ParamV.g u)) + HeckeWeil.Money.scale 0 q54
                      have q98 := HeckeWeil.Money.payLeft _ _ _ q52 _ (HeckeWeil.Money.payLeaf 0 1 q31)
                      let q99 := HeckeWeil.Money.scale 2 q30
                      have q100 := HeckeWeil.Money.payLeft _ _ _ (q97 + q84) _ (HeckeWeil.Money.payRight _ _ _ q99 _ q98)
                      have q101 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (ParamV.g u))) _ (HeckeWeil.Money.payLeaf 0 1 q54)
                      have q102 := HeckeWeil.Money.payRight _ _ _ (q99 + (HeckeWeil.Money.scale 1 q31 + q52)) _ (HeckeWeil.Money.payLeft _ _ _ q84 _ q101)
                      have q103 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q92 _ q100) (HeckeWeil.Money.payRight _ _ _ q92 _ q102)
                      let q104 := HeckeWeil.Money.scale 0 q31 + q52
                      have q105 := HeckeWeil.Money.payRight _ _ _ (q99 + q104) _ (@HeckeWeil.Money.payRight 1 q84 _ q97 q56 (@HeckeWeil.Money.payRight 1 q57 _ _ q56 (@HeckeWeil.Money.payLeaf 1 1 q56)))
                      have q108 := HeckeWeil.Money.payLeaf 0 1 (Real.log (ParamV.g u))
                      have q109 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q54) _ q108
                      have q110 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 80 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2 q56) _ q109
                      have q111 := HeckeWeil.Money.payRight _ _ _ (q50 + q104) _ q110
                      have q112 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q92 _ q111) (@HeckeWeil.Money.payRight 1 _ _ q92 q30 (@HeckeWeil.Money.payLeft 1 _ _ _ q30 (@HeckeWeil.Money.payLeft 1 q50 q99 q104 q30
                        (HeckeWeil.Money.payLeaf 1 1 q30))))
                      let q113 := HeckeWeil.Money.scale 0 (Real.log (ParamV.g u)) + HeckeWeil.Money.scale 0 q54 + (HeckeWeil.Money.scale 80 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + HeckeWeil.Money.scale 2 q56)
                      have q114 := HeckeWeil.Money.payLeft _ _ _ q113 _ (@HeckeWeil.Money.payRight 1 q104 _ q50 q51 (@HeckeWeil.Money.payRight 1 q52 _ _ q51 (@HeckeWeil.Money.payLeaf 1 1 q51)))
                      let q118 := HeckeWeil.Money.scale 2 q51
                      let q119 := q50 + (HeckeWeil.Money.scale 0 q31 + q118) + q113
                      have q120 := HeckeWeil.Money.payLeaf 0 2772400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                      have q121 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q120
                      have q122 := HeckeWeil.Money.payLeft _ _ _ q119 _ (HeckeWeil.Money.payLeft _ _ _ q91 _ q121)
                      let q123 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 40
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q91 + q119
                      have q124 := HeckeWeil.Money.payScale 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6931 q123 (q92 + q119) 1 q122
                      have q125 := HeckeWeil.Money.payLeaf 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q126 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q125
                      have q127 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q126
                      have q128 := HeckeWeil.Money.payLeft _ _ _ q119 _ (HeckeWeil.Money.payLeft _ _ _ q91 _ q127)
                      have q129 := HeckeWeil.Money.payScale 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q123 (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 40
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q91 + q119) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q128
                      have q130 := HeckeWeil.Money.payLeaf 0 2772800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                      have q131 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q130
                      have q132 := HeckeWeil.Money.payLeft _ _ _ q119 _ (HeckeWeil.Money.payLeft _ _ _ q91 _ q131)
                      have q133 := HeckeWeil.Money.payScale 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q123
                        (HeckeWeil.Money.scale 2772800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + (HeckeWeil.Money.scale 40
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q91 + q119) 1 q132
                      have q135 := HeckeWeil.Money.payLeft _ _ _ q113 _ (@HeckeWeil.Money.payRight 2 _ _ q50 q31 (@HeckeWeil.Money.payLeft 2 _ _ q118 q31 (@HeckeWeil.Money.payLeaf 0 2 q31)))
                      let q137 := q50 + (HeckeWeil.Money.scale 2 q31 + q118)
                      have q138 := HeckeWeil.Money.payLeaf 40 40 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                      have q139 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q56) _ q138
                      have q140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (ParamV.g u)) + HeckeWeil.Money.scale 0 q54) _ q139
                      have q141 := HeckeWeil.Money.payRight _ _ _ q61 _ (HeckeWeil.Money.payRight _ _ _ q137 _ q140)
                      have q143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 1 1 q56)
                      have q144 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (ParamV.g u)) + HeckeWeil.Money.scale 0 q54) _ q143
                      have q145 := HeckeWeil.Money.payRight _ _ _ q62 _ (HeckeWeil.Money.payRight _ _ _ q137 _ q144)
                      have q147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q31) _ (HeckeWeil.Money.payLeaf 1 1 q51)
                      have q148 := HeckeWeil.Money.payLeft _ _ _ (q97 + q58) _ (HeckeWeil.Money.payRight _ _ _ q50 _ q147)
                      have q154 := fun (q28 : q30 = q31 + q32) (q33 : 0 < q29) (q34 : q22 ≤ ParamV.g u) (q35 : Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q36) (q37 : Real.log 1 ≤ q31) (q38 : HeckeWeil.Money.scale 10000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q39 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q40 : Real.log 1 = 0)
                        (q41 : q42 < q7) (q43 : Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                        (q44 : HeckeWeil.Money.scale 1
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                        (q45 : q32 = HeckeWeil.Money.scale 40 q36) => have q67 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q63 (HeckeWeil.Money.payLeft _ _ _ q59 _ q66) (HeckeWeil.Money.flipEq _ _ q45) :);
                        have q80 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q74 q79 (@HeckeWeil.Money.flipEq _ _ q44) :); have q82 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q78 (HeckeWeil.Money.payRight _ _ _ q72 _ q81)
                        (@HeckeWeil.Money.flipEq _ _ q43) :); have q83 := (HeckeWeil.Money.stepLL _ _ _ q67 (HeckeWeil.Money.stepLL _ _ _ q80 q82) :); have q89 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 2 _)
                        (HeckeWeil.Money.payLeft _ _ _ q86 _ q88) (HeckeWeil.Money.flipEq _ _ q40) :); have q96 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q93 q95 (@HeckeWeil.Money.flipEq q30 _ q28) :); have q134 := (HeckeWeil.Money.stepTT _ _ _
                        (HeckeWeil.Money.payLt _ _ _ _ _ _ q124 q129 q39) (HeckeWeil.Money.payLt _ _ _ _ _ _ q129 q133 q38) :); have q136 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 q61 _ q119 _
                        (@HeckeWeil.Money.payRight 2 _ q91 _ _ (@HeckeWeil.Money.payLeft 2 _ _ q60 _ (HeckeWeil.Money.payLeaf 2 2 (Real.log 1))))) (HeckeWeil.Money.payRight _ _ _ q61 _ q135) q37 :);
                        have q142 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q141 (@HeckeWeil.Money.payLeft 40 q61 q62 _ q36 q49) q35 :); have q153 := (fun (q46 : 0 < q22) => have q106 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q103
                        (HeckeWeil.Money.payRight _ _ _ q92 _ q105) (@HeckeWeil.Money.flipEq q56 _ (@HeckeWeil.Money.DB.mulLogP q3 q7 q46)) :); have q107 := (HeckeWeil.Money.stepLL _ _ _ q89 (HeckeWeil.Money.stepLL _ _ _ q96 q106) :);
                        have q115 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.stepTL _ _ _ q46 q34) q33 :); have q116 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q115) :);
                        have q117 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q112 (HeckeWeil.Money.payRight _ _ _ q92 _ q114) q116 :); have q146 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q145 (@HeckeWeil.Money.payRight 1 _ _ q62 _
                        (@HeckeWeil.Money.payRight 1 _ _ q137 _ (@HeckeWeil.Money.payLeft 1 _ q97 q58 _ q109))) (HeckeWeil.Money.DB.logPosLe _ _ q46 q34) :); have q149 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                        (HeckeWeil.Money.payRight _ _ _ q62 _ q148) (@HeckeWeil.Money.payRight 1 _ q59 q62 q54 (@HeckeWeil.Money.payRight 1 _ _ q53 q54 (@HeckeWeil.Money.payLeft 1 q97 q55 q58 q54 q101)))
                        (HeckeWeil.Money.DB.logPosLt _ _ q115 q41) :); have q150 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q136 q142) (HeckeWeil.Money.stepLT _ _ _ q146 q149) :);
                        have q151 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q117 q134) q150 :); have q152 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q83 q107) q151 :);
                        (HeckeWeil.Money.crash _ q152 :) :); (HeckeWeil.Money.refuteLt _ _ q153 :)
                      have q155 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr q3)
                      have q156 := HeckeWeil.Money.Translate.yes _ _ q155 (And.left (ParamV.steps_bounds u))
                      have q157 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q156
                      have q158 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                      have q159 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                        (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                      have q160 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q159
                      have q161 := HeckeWeil.Money.NormLemma.tr _ _ _ q160 (@HeckeWeil.Money.NormLemma.ti1' _)
                      have q162 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q161
                      have q163 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q162) (HeckeWeil.Money.NormLemma.rr q2)
                      have q164 := HeckeWeil.Money.Translate.yes _ _ q163 (ParamV.y_big u)
                      have q165 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q164
                      have q166 := HeckeWeil.Money.DB.mulPP _ _ q157 (HeckeWeil.Money.DB.evenPos _ 40 q165)
                      have q167 := HeckeWeil.Money.DB.logPosLe _ _ HeckeWeil.Money.DB.onePos q156
                      have q168 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 39)
                      have q169 := HeckeWeil.Money.NormLemma.tr _ _ _ q168 (HeckeWeil.Money.NormLemma.rpnat q2 39)
                      have q170 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q2 40) q169
                      have q171 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q170 (HeckeWeil.Money.NormLemma.rr q3)
                      have q172 := HeckeWeil.Money.NormLemma.tr _ _ _ q171 (HeckeWeil.Money.NormLemma.ticomm (q2 ^ 40 :) q3)
                      have q173 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q172 (HeckeWeil.Money.NormLemma.rr (ParamV.g u))
                      have q174 := HeckeWeil.Money.NormLemma.ticomm q29 (ParamV.g u)
                      have q175 := HeckeWeil.Money.Translate.r_le (ParamV.h u) _ _ _ (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.NormLemma.tr _ _ _ q173 q174)
                      have q177 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                      have q179 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) * Nat.cast u.base.t) + HeckeWeil.Money.scale (nat_lit 1) (Real.log
                        (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))) _ (HeckeWeil.Money.payLeaf 1 1 q7)
                      have q180 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale (nat_lit 1) q7 + (HeckeWeil.Money.scale (nat_lit 0) (Real.log (HeckeWeil.Money.NormLemma.qp (nat_lit 1)
                        (nat_lit 0)) * Nat.cast u.base.t) + HeckeWeil.Money.scale (nat_lit 1) (Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.base.t)))))
                      have q190 := fun (q182 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q183 : HeckeWeil.Money.scale 10000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q185 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                        (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q182 :);
                        have q186 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                        (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q183 :); have q189 := (fun (q184 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                        have q187 := (HeckeWeil.Money.stepTL _ _ _ q186 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _))
                        (@HeckeWeil.Money.payZero 10000 _) q184) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q185 q187) :) :); (HeckeWeil.Money.refuteLe _ _ q189 :)
                      have q191 := HeckeWeil.Money.protectCut _ q190 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                      have q192 := Real.exp_pos (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                      have q193 := HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q162) (@HeckeWeil.Money.NormLemma.rr _)) (Param.t_big u.base)
                      have q194 := HeckeWeil.Money.DB.mulPP _ _ q191 (HeckeWeil.Money.stepTL _ _ _ q192 q193)
                      have q197 := fun (q1 : (¬ParamV.h u ≤ q2 ^ 40 * q3 * ParamV.g u :)) => have q176 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q175 q1) :); have q178 := (HeckeWeil.Money.protectCut _ q154
                        (HeckeWeil.Money.DB.mulLogP _ _ q166) q166 (HeckeWeil.Money.flipEq _ q22 (ParamV.g_eq u)) (@HeckeWeil.Money.DB.logPosLe _ q2
                        (@Real.exp_pos _) q164) q167 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q176 (@Real.log_exp _) q177 (HeckeWeil.Money.DB.powLog q2 40) :);
                        have q181 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q179 q180 (HeckeWeil.Money.protectCut _ q27 q178 q157) :); have q195 := (HeckeWeil.Money.stepLT _ _ _ q181 (HeckeWeil.Money.payLt _ _ _ _ _ _ q180 q10 q194) :);
                        (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q20 q195) :)
                      exact Classical.byContradiction q197)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 : ℝ := Nat.cast u.Y
                      let q3 : ℝ := Nat.cast (ParamV.steps u)
                      let q4 := @HMul.hMul ℝ ℝ ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) 0.001) (ParamV.h u)
                      let q6 : ℝ := Nat.cast u.base.t
                      let q7 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q6)
                      let q8 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q6
                      let q9 := Real.log (Nat.cast (Param.r u.base))
                      let q13 := HeckeWeil.Money.NormLemma.qp 99 0 * q9
                      let q14 := q13 ^ HeckeWeil.Money.NormLemma.qp 0 999
                      let q16 := q3 * q2 ^ 40
                      let q17 := Real.log q16
                      let q18 := Real.log q3
                      let q19 := Real.log (q2 ^ 40)
                      let q23 := q9 * q3
                      let q25 := Real.log q2
                      let q27 := Real.log (q6 ^ HeckeWeil.Money.NormLemma.qp 0 99999999)
                      let q29 := Real.log q6
                      let q39 := q14 * q9
                      let q40 := ParamV.g u * q16
                      let q46 := Real.log q13
                      let q47 := HeckeWeil.Money.scale 40960000 q46
                      let q48 := Real.log q14
                      let q49 := HeckeWeil.Money.scale 40960000000 q48
                      let q50 := q47 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q49)
                      let q51 := Real.log q39
                      let q52 := HeckeWeil.Money.scale 40960000000 q51
                      have q53 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000000000000 q25) _ (HeckeWeil.Money.payLeaf 0 40960000000 q19)
                      have q54 := HeckeWeil.Money.payRight _ _ _ q50 _ (HeckeWeil.Money.payRight _ _ _ q52 _ q53)
                      let q55 := Real.log q9
                      let q56 := HeckeWeil.Money.scale 41000960000 q55
                      let q57 := HeckeWeil.Money.scale 81920000 (Real.log 1) + q56
                      let q58 := HeckeWeil.Money.scale 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q57
                      let q59 := HeckeWeil.Money.scale 283815467417600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q58
                      let q60 := HeckeWeil.Money.scale 40960000000 q17
                      let q61 := Real.log q40
                      let q62 := HeckeWeil.Money.scale 40960000000 q61
                      let q63 := q60 + (HeckeWeil.Money.scale 81920000000 q18 + q62)
                      let q64 := HeckeWeil.Money.scale 40960000000 (Real.log (ParamV.g u))
                      let q65 := q64 + (HeckeWeil.Money.scale 4096000000000000 q27 + HeckeWeil.Money.scale 40960000 q29)
                      let q66 := q63 + q65
                      let q67 := Real.log q23
                      let q68 := HeckeWeil.Money.scale 40960000000 q67
                      let q69 := q68 + HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                      let q70 := Real.log q8
                      let q71 := HeckeWeil.Money.scale 40960000 q70
                      let q72 := q71 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                      let q73 := HeckeWeil.Money.scale 4094279680000000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q69 + q72
                      let q74 := q66 + q73
                      have q75 := HeckeWeil.Money.payLeft _ _ _ q74 _ (HeckeWeil.Money.payRight _ _ _ q59 _ q54)
                      have q76 := HeckeWeil.Money.payLeaf 4096000000000000 1638400000000 q25
                      have q77 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q19) _ q76
                      have q78 := HeckeWeil.Money.payRight _ _ _ q50 _ (HeckeWeil.Money.payRight _ _ _ q52 _ q77)
                      have q79 := HeckeWeil.Money.payLeft _ _ _ q74 _ (HeckeWeil.Money.payRight _ _ _ q59 _ q78)
                      let q80 := q52 + (HeckeWeil.Money.scale 0 q19 + HeckeWeil.Money.scale 4097638400000000 q25)
                      let q81 := q50 + q80
                      let q82 := q59 + q81 + q74
                      have q83 := HeckeWeil.Money.payScale 40960000000 40 (q59 + (q50 + (q52 + (HeckeWeil.Money.scale 0 q19 + HeckeWeil.Money.scale 4096000000000000 q25))) + q74) q82 q25 q79
                      have q85 := HeckeWeil.Money.payLeaf 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 40942796800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                      have q86 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q85
                      have q87 := HeckeWeil.Money.payLeft _ _ _ q81 _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q86)
                      let q88 := HeckeWeil.Money.scale 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q58 + q81
                      let q89 := q88 + q74
                      have q90 := HeckeWeil.Money.payScale 4094279680000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q89 q82 1 (HeckeWeil.Money.payLeft _ _ _ q74 _ q87)
                      have q91 := HeckeWeil.Money.payLeaf 4094279680000000 4094279680000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                      have q92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1) _ q91
                      have q93 := HeckeWeil.Money.payLeft _ _ _ q81 _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q92)
                      have q94 := HeckeWeil.Money.payScale 4094279680000000 1 q89
                        (HeckeWeil.Money.scale 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 8188559360000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q58 + q81 + q74)
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q74 _ q93)
                      have q96 := HeckeWeil.Money.payLeaf 4094279680000000 4094279680000000 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                      have q97 := HeckeWeil.Money.payLeft _ _ _ q72 _ (HeckeWeil.Money.payLeft _ _ _ q69 _ q96)
                      have q98 := HeckeWeil.Money.payRight _ _ _ q88 _ (HeckeWeil.Money.payRight _ _ _ q66 _ q97)
                      have q101 := HeckeWeil.Money.payLeaf 81920000 81920000 (Real.log 1)
                      have q102 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q56 _ q101)
                      have q103 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q102
                      let q104 := HeckeWeil.Money.scale 8188559360000000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q69
                      have q105 := HeckeWeil.Money.payLeft _ _ _ (q66 + (q104 + q72)) _ (HeckeWeil.Money.payLeft _ _ _ q81 _ q103)
                      have q107 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                      have q108 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q107
                      have q109 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payRight _ _ _ q71 _ q108)
                      let q110 := HeckeWeil.Money.scale 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 163840000 (Real.log 1) + q56))
                      let q111 := q110 + q81
                      have q112 := HeckeWeil.Money.payRight _ _ _ q111 _ (HeckeWeil.Money.payRight _ _ _ q66 _ q109)
                      let q113 := q66 + (q104 + (q71 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                      have q114 := HeckeWeil.Money.payScale 40960000 1 (q111 + q113) (q111 + (q66 + (q104 + (q71 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q112
                      have q115 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                      have q116 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q115
                      have q117 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payRight _ _ _ q71 _ q116)
                      have q118 := HeckeWeil.Money.payRight _ _ _ q111 _ (HeckeWeil.Money.payRight _ _ _ q66 _ q117)
                      have q119 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                      have q120 := HeckeWeil.Money.payRight _ _ _ q47 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q119)
                      have q121 := HeckeWeil.Money.payRight _ _ _ q110 _ (HeckeWeil.Money.payLeft _ _ _ q80 _ q120)
                      let q123 := HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q49
                      let q124 := q47 + q123
                      let q125 := q124 + q80
                      have q126 := HeckeWeil.Money.payLeaf 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      let q127 := HeckeWeil.Money.scale 122880000 (Real.log 1) + q56
                      have q128 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q126)
                      have q129 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q128)
                      let q130 := HeckeWeil.Money.scale 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127)
                      let q131 := q130 + q125
                      have q132 := HeckeWeil.Money.payScale 40960000 2 (q131 + q113)
                        (HeckeWeil.Money.scale 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127) + q125 + q113) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q129
                      have q133 := HeckeWeil.Money.payLeaf 122880000 40960000 (Real.log 1)
                      have q134 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q56 _ q133)
                      have q135 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q134
                      have q136 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q135)
                      have q137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q115
                      have q138 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payRight _ _ _ q71 _ q137)
                      have q139 := HeckeWeil.Money.payRight _ _ _ q131 _ (HeckeWeil.Money.payRight _ _ _ q66 _ q138)
                      have q142 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 q29) _ (HeckeWeil.Money.payLeaf 0 4096000000000000 q27)
                      have q143 := HeckeWeil.Money.payRight _ _ _ q63 _ (HeckeWeil.Money.payRight _ _ _ q64 _ q142)
                      let q144 := q71 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                      let q145 := q104 + q144
                      have q146 := HeckeWeil.Money.payRight _ _ _ q131 _ (HeckeWeil.Money.payLeft _ _ _ q145 _ q143)
                      let q147 := HeckeWeil.Money.scale 0 q27
                      let q148 := q147 + HeckeWeil.Money.scale 40960000 q29
                      let q149 := q131 + (q63 + (q64 + q148) + q145)
                      have q150 := HeckeWeil.Money.payScale 40960000 100000000 q149 (q131 + (q66 + q145)) q27 q146
                      have q151 := HeckeWeil.Money.payRight _ _ _ q63 _ (@HeckeWeil.Money.payRight 40960000 q148 _ q64 q29 (@HeckeWeil.Money.payRight 40960000 _ _ q147 q29 (@HeckeWeil.Money.payLeaf 40960000 40960000 q29)))
                      have q152 := HeckeWeil.Money.payRight _ _ _ q131 _ (HeckeWeil.Money.payLeft _ _ _ q145 _ q151)
                      let q153 := q147 + HeckeWeil.Money.scale 81920000 q29
                      let q154 := q64 + q153
                      have q155 := HeckeWeil.Money.payScale 40960000 1 q149 (q131 + (q63 + q154 + q145)) q29 q152
                      have q157 := HeckeWeil.Money.payLeft _ _ _ q145 _ (@HeckeWeil.Money.payLeft 40960000000 _ q63 q154 q17 (@HeckeWeil.Money.payLeft 40960000000 _ q60 _ q17 (@HeckeWeil.Money.payLeaf 0 40960000000 q17)))
                      have q158 := HeckeWeil.Money.payLeaf 81920000000 40960000000 q18
                      have q159 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q17) _ (HeckeWeil.Money.payLeft _ _ _ q62 _ q158)
                      have q160 := HeckeWeil.Money.payLeft _ _ _ q145 _ (HeckeWeil.Money.payLeft _ _ _ q154 _ q159)
                      have q161 := HeckeWeil.Money.payRight _ _ _ q130 _ (@HeckeWeil.Money.payRight 40960000000 q80 _ q124 q19 (@HeckeWeil.Money.payRight 40960000000 _ _ q52 q19 (@HeckeWeil.Money.payLeft 40960000000 _ _ _ q19
                        (HeckeWeil.Money.payLeaf 0 40960000000 q19))))
                      let q162 := HeckeWeil.Money.scale 0 q17 + (HeckeWeil.Money.scale 122880000000 q18 + q62) + q154 + q145
                      have q163 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q131 _ q160) (HeckeWeil.Money.payLeft _ _ _ q162 _ q161)
                      let q165 := HeckeWeil.Money.scale 40960000000 q19 + HeckeWeil.Money.scale 4097638400000000 q25
                      let q166 := q52 + q165
                      have q167 := HeckeWeil.Money.payLeft _ _ _ q166 _ (@HeckeWeil.Money.payLeft 40960000 _ q47 q123 q46 (@HeckeWeil.Money.payLeaf 0 40960000 q46))
                      have q168 := HeckeWeil.Money.payLeft _ _ _ q162 _ (HeckeWeil.Money.payRight _ _ _ q130 _ q167)
                      let q169 := HeckeWeil.Money.scale 0 q46
                      let q170 := q130 + (q169 + q123 + q166) + q162
                      have q171 := HeckeWeil.Money.payScale 40960000 1 q170 (q130 + (q124 + q166) + q162) q46 q168
                      have q172 := HeckeWeil.Money.payLeft _ _ _ q166 _ (@HeckeWeil.Money.payRight 40960000000 q123 _ q169 q48 (@HeckeWeil.Money.payRight 40960000000 q49 _ _ q48 (@HeckeWeil.Money.payLeaf 40960000000 40960000000 q48)))
                      have q173 := HeckeWeil.Money.payLeft _ _ _ q162 _ (HeckeWeil.Money.payRight _ _ _ q130 _ q172)
                      let q174 := HeckeWeil.Money.scale 81920000000 q48
                      let q175 := q169 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q174) + q166
                      let q176 := q130 + q175
                      have q177 := HeckeWeil.Money.payScale 40960000 1000 q170 (q176 + q162) q48 q173
                      have q181 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000000 q18) _ (HeckeWeil.Money.payLeaf 0 40960000000 q61)
                      have q182 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q17) _ q181
                      have q183 := HeckeWeil.Money.payLeft _ _ _ q145 _ (HeckeWeil.Money.payLeft _ _ _ q154 _ q182)
                      have q184 := HeckeWeil.Money.payLeaf 40960000000 40960000000 (Real.log (ParamV.g u))
                      let q185 := HeckeWeil.Money.scale 0 q61
                      have q186 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q17 + (HeckeWeil.Money.scale 122880000000 q18 + q185)) _ (HeckeWeil.Money.payLeft _ _ _ q153 _ q184)
                      have q187 := HeckeWeil.Money.payRight _ _ _ q176 _ (HeckeWeil.Money.payLeft _ _ _ q145 _ q186)
                      let q188 := HeckeWeil.Money.scale 81920000000 (Real.log (ParamV.g u)) + q153
                      have q189 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000000 q18 + q185) _ (HeckeWeil.Money.payLeaf 0 40960000000 q17)
                      have q190 := HeckeWeil.Money.payLeft _ _ _ q145 _ (HeckeWeil.Money.payLeft _ _ _ q188 _ q189)
                      have q191 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q187 (HeckeWeil.Money.payRight _ _ _ q176 _ q190)
                      have q195 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 40960000000 q67)
                      have q196 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8188559360000000 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q195
                      let q197 := q60 + (HeckeWeil.Money.scale 122880000000 q18 + q185) + q188
                      have q198 := HeckeWeil.Money.payRight _ _ _ q197 _ (HeckeWeil.Money.payLeft _ _ _ q144 _ q196)
                      have q199 := HeckeWeil.Money.payLeaf 41000960000 40960000000 q55
                      have q200 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q199
                      have q201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ q200
                      have q202 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q201
                      let q203 := HeckeWeil.Money.scale 0 q67
                      let q204 := HeckeWeil.Money.scale 8188559360000000 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (q203 + HeckeWeil.Money.scale 40960000 (Real.log (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)))) + q144
                      have q205 := HeckeWeil.Money.payLeft _ _ _ (q197 + q204) _ (HeckeWeil.Money.payLeft _ _ _ q175 _ q202)
                      have q206 := HeckeWeil.Money.payLeft _ _ _ q188 _ (@HeckeWeil.Money.payRight 40960000000 _ _ q60 q18 (@HeckeWeil.Money.payLeft 40960000000 _ _ q185 q18 (@HeckeWeil.Money.payLeaf 122880000000 40960000000 q18)))
                      have q207 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 122880000 (Real.log 1) + HeckeWeil.Money.scale 81960960000 q55)) + q175) _ (HeckeWeil.Money.payLeft _ _ _ q204 _ q206)
                      have q213 := fun (q208 : 0 < q40) (q209 : 0 ≤ q16) => have q212 := (fun (q210 : ParamV.g u ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q210 q209) q208 :); (HeckeWeil.Money.refuteLe _ _ q212 :)
                      let q217 := HeckeWeil.Money.scale 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 122880000 (Real.log 1) + HeckeWeil.Money.scale 81920000000 q55))
                      have q218 := HeckeWeil.Money.payRight _ _ _ q217 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q166 _ (@HeckeWeil.Money.payRight 40960000 _ _ q169 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q174 _ q119)))
                      let q219 := q60 + (HeckeWeil.Money.scale 163840000000 q18 + q185)
                      let q220 := q219 + q188 + q204
                      have q221 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 81920000000 40960000 q55)
                      have q222 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ q221
                      have q223 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q222
                      have q224 := HeckeWeil.Money.payLeft _ _ _ q220 _ (HeckeWeil.Money.payLeft _ _ _ q175 _ q223)
                      have q225 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q220 _ q218) q224
                      have q226 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q174) _ (HeckeWeil.Money.payLeaf 0 40960000 q46)
                      have q227 := HeckeWeil.Money.payRight _ _ _ q217 _ (HeckeWeil.Money.payLeft _ _ _ q166 _ q226)
                      have q233 := fun (q228 : 0 < q23) (q229 : 0 ≤ q3) => have q232 := (fun (q230 : q9 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q230 q229) q228 :); (HeckeWeil.Money.refuteLe _ _ q232 :)
                      have q240 := HeckeWeil.Money.payLeaf 40960000000 40960000000 q48
                      have q241 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q240
                      have q242 := HeckeWeil.Money.payLeft _ _ _ q166 _ (HeckeWeil.Money.payRight _ _ _ q47 _ q241)
                      let q243 := HeckeWeil.Money.scale 122880000 (Real.log 1) + HeckeWeil.Money.scale 40960000000 q55
                      let q244 := HeckeWeil.Money.scale 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q243
                      let q245 := HeckeWeil.Money.scale 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q244
                      have q246 := HeckeWeil.Money.payLeft _ _ _ q220 _ (HeckeWeil.Money.payRight _ _ _ q245 _ q242)
                      have q247 := HeckeWeil.Money.payLeaf 40960000000 40960000000 q55
                      have q248 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q247
                      have q249 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ q248
                      have q250 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q249
                      have q251 := HeckeWeil.Money.payLeft _ _ _ (q47 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q174) + q166) _ q250
                      have q252 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q246 (HeckeWeil.Money.payLeft _ _ _ q220 _ q251)
                      have q253 := HeckeWeil.Money.payRight _ _ _ q245 _ (@HeckeWeil.Money.payRight 40960000000 q166 _ q50 q51 (@HeckeWeil.Money.payLeft 40960000000 q52 _ q165 q51 (@HeckeWeil.Money.payLeaf 40960000000 40960000000 q51)))
                      have q258 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                      have q259 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8188559360000000 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payRight _ _ _ q203 _ q258)
                      let q260 := q219 + (HeckeWeil.Money.scale 81920000000 (Real.log (ParamV.g u)) + q148)
                      have q261 := HeckeWeil.Money.payRight _ _ _ q260 _ (HeckeWeil.Money.payLeft _ _ _ q144 _ q259)
                      let q262 := HeckeWeil.Money.scale 81920000000 q51
                      let q263 := q50 + (q262 + q165)
                      let q264 := q245 + q263
                      have q265 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000000 (Real.log (ParamV.g u))) _ (@HeckeWeil.Money.payRight 40960000 _ _ q147 q29 (@HeckeWeil.Money.payLeaf 40960000 40960000 q29))
                      have q266 := HeckeWeil.Money.payLeft _ _ _ q204 _ (HeckeWeil.Money.payRight _ _ _ q219 _ q265)
                      have q267 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q264 _ q261) (HeckeWeil.Money.payRight _ _ _ q264 _ q266)
                      let q268 := q203 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                      let q269 := HeckeWeil.Money.scale 8188559360000000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q268
                      have q270 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
                        (HeckeWeil.Money.payLeaf 40960000 40960000 q70)
                      have q271 := HeckeWeil.Money.payRight _ _ _ q260 _ (HeckeWeil.Money.payRight _ _ _ q269 _ q270)
                      have q275 := HeckeWeil.Money.payLeaf 0 283774524620800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1
                      have q276 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q275
                      have q277 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payLeft _ _ _ q244 _ q276)
                      let q278 := HeckeWeil.Money.scale 81920000 q70
                      let q279 := q260 + (q269 + (q278 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
                      let q280 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q244 + q263 + q279
                      have q281 := HeckeWeil.Money.payScale 40942796800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131853572 6931 q280 (q264 + q279) 1
                        (HeckeWeil.Money.payLeft _ _ _ q279 _ q277)
                      have q282 := HeckeWeil.Money.payLeaf 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q283 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q243 _ q282)
                      have q284 := HeckeWeil.Money.payLeft _ _ _ q279 _ (HeckeWeil.Money.payLeft _ _ _ q263 _ q283)
                      let q285 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 818855936000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002637071440000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q243) + q263 + q279
                      have q286 := HeckeWeil.Money.payScale 40942796800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131853572 10000 q280 q285 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) q284
                      have q288 := HeckeWeil.Money.payLeaf 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318345510000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q289 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q243 _ q288)
                      have q290 := HeckeWeil.Money.payLeft _ _ _ q279 _ (HeckeWeil.Money.payLeft _ _ _ q263 _ q289)
                      let q291 := HeckeWeil.Money.scale 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q243
                      let q292 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q291 + q263 + q279
                      have q293 := HeckeWeil.Money.payScale 40942796800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 10000 q292 q285 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) q290
                      have q294 := HeckeWeil.Money.payLeaf 0 283815467417600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1
                      have q295 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q294
                      have q296 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payLeft _ _ _ q291 _ q295)
                      let q297 := HeckeWeil.Money.scale 283815467417600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q291 + q263 + q279
                      have q298 := HeckeWeil.Money.payScale 40942796800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 6932 q292 q297 1 (HeckeWeil.Money.payLeft _ _ _ q279 _ q296)
                      have q299 := HeckeWeil.Money.payLeaf 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 190210000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q300 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 283815467417600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q243 _ q299)
                      have q301 := HeckeWeil.Money.payLeft _ _ _ q279 _ (HeckeWeil.Money.payLeft _ _ _ q263 _ q300)
                      let q302 := HeckeWeil.Money.scale 283815467417600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q244
                      let q303 := q302 + q263
                      let q304 := q303 + q279
                      have q305 := HeckeWeil.Money.payScale 10000 19021 q304 q297 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q301
                      have q306 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q107
                      have q307 := HeckeWeil.Money.payRight _ _ _ q269 _ (HeckeWeil.Money.payRight _ _ _ q278 _ q306)
                      have q308 := HeckeWeil.Money.payRight _ _ _ q303 _ (HeckeWeil.Money.payRight _ _ _ q260 _ q307)
                      let q309 := q278 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
                      have q310 := HeckeWeil.Money.payScale 10000 4096 q304 (q303 + (q260 + (q269 + q309))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q308
                      have q311 := HeckeWeil.Money.payRight _ _ _ q303 _ (@HeckeWeil.Money.payRight 4094279680000000 _ _ q260 _ (@HeckeWeil.Money.payLeft 4094279680000000 _ q269 q309 _
                        (@HeckeWeil.Money.payLeft 4094279680000000 _ _ q268 _ q96)))
                      have q312 := HeckeWeil.Money.payRight _ _ _ q50 _ (@HeckeWeil.Money.payRight 4094279680000000 q165 _ q262 q25 (@HeckeWeil.Money.payRight 4094279680000000 _ _ _ q25
                        (@HeckeWeil.Money.payLeaf 4097638400000000 4094279680000000 q25)))
                      let q313 := HeckeWeil.Money.scale 4094279680000000 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q268 + q309
                      let q314 := q260 + q313
                      have q315 := HeckeWeil.Money.payLeft _ _ _ q314 _ (HeckeWeil.Money.payRight _ _ _ q302 _ q312)
                      have q319 := HeckeWeil.Money.payLeaf 4095918080000000 4096000000000000 q25
                      have q320 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000000 q19) _ q319
                      have q321 := HeckeWeil.Money.payRight _ _ _ q50 _ (HeckeWeil.Money.payRight _ _ _ q262 _ q320)
                      have q322 := HeckeWeil.Money.payLeft _ _ _ q314 _ (HeckeWeil.Money.payRight _ _ _ q302 _ q321)
                      let q323 := HeckeWeil.Money.scale 40960000000 q19 + HeckeWeil.Money.scale 4095918080000000 q25
                      let q324 := q302 + (q50 + (q262 + q323))
                      have q325 := HeckeWeil.Money.payRight _ _ _ q324 _ (@HeckeWeil.Money.payLeft 4096000000000000 q260 _ q313 q27 (@HeckeWeil.Money.payRight 4096000000000000 _ _ q219 q27
                        (@HeckeWeil.Money.payRight 4096000000000000 q148 _ _ q27 q142)))
                      have q326 := HeckeWeil.Money.payRight _ _ _ q324 _ (@HeckeWeil.Money.payLeft 40960000000 _ _ q313 _ (@HeckeWeil.Money.payRight 40960000000 q65 _ q219 _ (@HeckeWeil.Money.payLeft 40960000000 q64 _ _ _ q184)))
                      let q327 := q219 + q65
                      have q328 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 0 40960000000 q67)
                      have q329 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4094279680000000 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q328
                      have q330 := HeckeWeil.Money.payRight _ _ _ q327 _ (HeckeWeil.Money.payLeft _ _ _ q309 _ q329)
                      have q333 := HeckeWeil.Money.payRight _ _ _ q302 _ (@HeckeWeil.Money.payRight 40960000000 _ _ q50 q51 (@HeckeWeil.Money.payLeft 40960000000 q52 q262 q323 q51 (@HeckeWeil.Money.payLeaf 40960000000 40960000000 q51)))
                      let q334 := HeckeWeil.Money.scale 4094279680000000 (Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (q68 + HeckeWeil.Money.scale 0 (Real.log (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))))
                      let q335 := q334 + q309
                      have q336 := HeckeWeil.Money.payLeft _ _ _ (q327 + q335) _ q333
                      have q337 := HeckeWeil.Money.payLeft _ _ _ q335 _ (@HeckeWeil.Money.payLeft 40960000000 q219 _ q65 q61 (@HeckeWeil.Money.payRight 40960000000 _ _ q60 q61 (@HeckeWeil.Money.payRight 40960000000 q185 q62 _ q61
                        (HeckeWeil.Money.payLeaf 0 40960000000 q61))))
                      let q338 := q50 + (q52 + q323)
                      let q339 := q302 + q338
                      have q342 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
                        (HeckeWeil.Money.payLeaf 40960000 40960000 q70)
                      let q343 := q60 + (HeckeWeil.Money.scale 163840000000 q18 + q62) + q65
                      have q344 := HeckeWeil.Money.payRight _ _ _ q343 _ (HeckeWeil.Money.payRight _ _ _ q334 _ q342)
                      have q345 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 40960000000 40960000 q55)
                      have q346 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ q345
                      have q347 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 283815467417600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q346
                      let q348 := q343 + (q334 + q72)
                      have q349 := HeckeWeil.Money.payLeft _ _ _ q348 _ (HeckeWeil.Money.payLeft _ _ _ q338 _ q347)
                      have q351 := HeckeWeil.Money.payLeaf 81920000 40960000 (Real.log 1)
                      have q352 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q56 _ q351)
                      have q353 := HeckeWeil.Money.payRight _ _ _
                        (HeckeWeil.Money.scale 283815467417600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q352
                      have q354 := HeckeWeil.Money.payLeft _ _ _ q348 _ (HeckeWeil.Money.payLeft _ _ _ q338 _ q353)
                      have q355 := HeckeWeil.Money.payLeft _ _ _ q348 _ (@HeckeWeil.Money.payLeft 81920000 _ q59 q338 _ (@HeckeWeil.Money.payRight 81920000 _ q58 _ _ (@HeckeWeil.Money.payLeft 81920000 _ _ q57 _ q126)))
                      let q356 := q59 + q338
                      have q357 := HeckeWeil.Money.payScale 40960000 2
                        (HeckeWeil.Money.scale 283815467417600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 4094279680000000
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 409427968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q57) + q338 + q348) (q356 + q348) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q355
                      have q358 := HeckeWeil.Money.payRight _ _ _ q343 _ (@HeckeWeil.Money.payLeft 40960000 q334 _ q72 _ (@HeckeWeil.Money.payRight 40960000 _ q69 _ _ (@HeckeWeil.Money.payRight 40960000 _ _ q68 _ q258)))
                      have q359 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q357 (HeckeWeil.Money.payRight _ _ _ q356 _ q358)
                      have q360 := HeckeWeil.Money.payLeft _ _ _ q65 _ (@HeckeWeil.Money.payRight 81920000000 _ _ q60 q18 (@HeckeWeil.Money.payLeft 81920000000 _ _ q62 q18 (@HeckeWeil.Money.payLeaf 81920000000 81920000000 q18)))
                      have q361 := HeckeWeil.Money.payRight _ _ _ q356 _ (HeckeWeil.Money.payLeft _ _ _ q73 _ q360)
                      have q362 := HeckeWeil.Money.payRight _ _ _ q50 _ (@HeckeWeil.Money.payRight 81920000000 q323 _ q52 q25 (@HeckeWeil.Money.payRight 81920000000 _ _ _ q25 (@HeckeWeil.Money.payLeaf 4095918080000000 81920000000 q25)))
                      have q363 := HeckeWeil.Money.payLeft _ _ _ q74 _ (HeckeWeil.Money.payRight _ _ _ q59 _ q362)
                      have q368 := fun (q5 : q7 = q8 → 0 < q9 → q9 ≤ q7 → 0 < q8) (q10 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                        (q11 : q8 ≤ q9) (q12 : 0 ≤ q14) (q15 : q17 = q18 + q19) (q20 : q9 ≤ q7) (q21 : q7 = q8) (q22 : ParamV.g u ≤ q23) (q24 : q18 ≤ q25) (q26 : q25 ≤ q27)
                        (q28 : HeckeWeil.Money.scale 100000000 q27 = HeckeWeil.Money.scale 1 q29) (q30 : Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q25) (q31 : 0 ≤ q16) (q32 : HeckeWeil.Money.scale 19021 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (q33 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q34 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
                        (HeckeWeil.Money.NormLemma.qp 3 0)) (q35 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q36 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000
                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q37 : Real.log 1 = 0) (q38 : q39 < q40) (q41 : 0 ≤ q3) (q42 : Real.log (Real.exp
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                        (q43 : HeckeWeil.Money.scale 1
                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                        (q44 : q19 = HeckeWeil.Money.scale 40 q25) => have q84 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q75 q83 (HeckeWeil.Money.weakenEq _ _ q44) :); have q95 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q90 q94
                        (@HeckeWeil.Money.flipEq _ _ q43) :); have q99 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q74 _ q93) q98 (@HeckeWeil.Money.flipEq _ _ q42) :); have q100 := (HeckeWeil.Money.stepLL _ _ _ q84
                        (HeckeWeil.Money.stepLL _ _ _ q95 q99) :); have q106 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 81920000 _) q105 (HeckeWeil.Money.flipEq _ _ q37) :);
                        have q122 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q114 q118) (HeckeWeil.Money.payLeft _ _ _ q113 _ q121) (@HeckeWeil.Money.flipEq _ _ q34) :);
                        have q140 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q132 q136) q139 (@HeckeWeil.Money.flipEq _ _ q33) :); have q141 := (HeckeWeil.Money.stepLL _ _ _ q106
                        (HeckeWeil.Money.stepLL _ _ _ q122 q140) :); have q156 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q150 q155 (@HeckeWeil.Money.weakenEq _ _ q28) :); have q164 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                        (HeckeWeil.Money.payRight _ _ _ q131 _ q157) q163 (@HeckeWeil.Money.weakenEq q17 _ q15) :); have q316 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q305 q310 q32)
                        (HeckeWeil.Money.payLe _ _ _ _ _ _ q311 q315 q30) :); have q317 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q293 q298 q35) q316 :); have q364 := (HeckeWeil.Money.stepLL _ _ _
                        (HeckeWeil.Money.payLe _ _ _ _ _ _ q354 q359 q10) (HeckeWeil.Money.payLe _ _ _ _ _ _ q361 q363 q24) :); have q367 := (fun (q45 : 0 ≤ q9) => have q178 := (HeckeWeil.Money.DB.Same.nn
                        (HeckeWeil.Money.DB.scaleSame 99 0 q9) q45 :); have q179 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 999 q178) :); have q180 := (HeckeWeil.Money.stepLL _ _ _ q164
                        (HeckeWeil.Money.payLe _ _ _ _ _ _ q171 q177 q179) :); have q192 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.DB.mulNN _ _ q12 q45) q38 :); have q193 := (HeckeWeil.Money.weakenEq _ _
                        (HeckeWeil.Money.DB.mulLogP _ _ q192) :); have q194 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q176 _ q183) q191 q193 :); have q214 := (HeckeWeil.Money.stepTL _ _ _
                        (HeckeWeil.Money.protectCut _ q213 q192 q31) q22 :); have q215 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q214) :); have q216 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                        (HeckeWeil.Money.payRight _ _ _ q176 _ q198) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q205 q207) q215 :); have q234 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q9)
                        (HeckeWeil.Money.protectCut _ q233 q214 q41) :); have q235 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q234) :); have q236 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q225
                        (HeckeWeil.Money.payLeft _ _ _ q220 _ q227) q235 :); have q237 := (HeckeWeil.Money.stepLL _ _ _ q194 (HeckeWeil.Money.stepLL _ _ _ q216 q236) :); have q238 := (HeckeWeil.Money.stepLL _ _ _
                        (HeckeWeil.Money.stepLL _ _ _ q156 q180) q237 :); have q239 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q100 q141) q238 :); have q254 := (HeckeWeil.Money.DB.rpPos _
                        (HeckeWeil.Money.NormLemma.qp 0 999) q234 :); have q255 := (HeckeWeil.Money.DB.mulPP _ _ q254 (HeckeWeil.Money.protectCut _ q233 q214 q41) :); have q256 := (HeckeWeil.Money.flipEq _ _
                        (HeckeWeil.Money.DB.mulLogP _ _ q255) :); have q257 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q252 (HeckeWeil.Money.payLeft _ _ _ q220 _ q253) q256 :); have q272 := (q5 q21
                        (HeckeWeil.Money.protectCut _ q233 q214 q41) q20 :); have q273 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q272) :); have q274 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q267
                        (HeckeWeil.Money.payRight _ _ _ q264 _ q271) q273 :); have q287 := (HeckeWeil.Money.stepLT _ _ _ q274 (HeckeWeil.Money.payLt _ _ _ _ _ _ q281 q286 q36) :); have q318 := (HeckeWeil.Money.stepTT _ _ _
                        (HeckeWeil.Money.stepLT _ _ _ q257 q287) q317 :); have q331 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ q213 q192 q31) q22 :); have q332 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q326
                        (HeckeWeil.Money.payRight _ _ _ q324 _ q330) q331 :); have q340 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q336 (HeckeWeil.Money.payRight _ _ _ q339 _ q337) (HeckeWeil.Money.DB.logPosLt _ _ q255 q38) :);
                        have q341 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q322 q325 q26) (HeckeWeil.Money.stepLT _ _ _ q332 q340) :); have q350 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                        (HeckeWeil.Money.payRight _ _ _ q339 _ q344) q349 (@HeckeWeil.Money.Bridge.cmpLe _ q8 q70 (@HeckeWeil.Money.Bridge.right q8) _ q9 q55 (@HeckeWeil.Money.Bridge.right q9) q272 q11) :);
                        have q365 := (HeckeWeil.Money.stepTL _ _ _ q341 (HeckeWeil.Money.stepLL _ _ _ q350 q364) :); have q366 := (HeckeWeil.Money.stepLT _ _ _ q239 (HeckeWeil.Money.stepTT _ _ _ q318 q365) :);
                        (HeckeWeil.Money.crash _ q366 :) :); (HeckeWeil.Money.refuteLe _ _ q367 :)
                      have q373 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q8) _ (HeckeWeil.Money.payLeaf 0 1 q7)
                      have q374 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q9) _ q373
                      have q375 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q7) _ (HeckeWeil.Money.payLeaf 1 1 q8)
                      have q376 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q9) _ q375
                      have q382 := fun (q369 : q7 = q8) (q370 : 0 < q9) (q371 : q9 ≤ q7) => have q377 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q374 q376 (HeckeWeil.Money.weakenEq _ _ q369) :); have q378 := (HeckeWeil.Money.stepLT _ _ _ q377
                        (@HeckeWeil.Money.payLt 0 _ _ _ _ q9 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ _ _ q9 (@HeckeWeil.Money.payLeaf 1 1 q9)) q370) :); have q381 := (fun (q372 : q8 ≤ 0) =>
                        have q379 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q8 _ (@HeckeWeil.Money.payRight 1 _ _ _ q8 q375) (@HeckeWeil.Money.payZero 1 _) q372) (@HeckeWeil.Money.payLe 1 _ _ _ q9 q7
                        (@HeckeWeil.Money.payLeft 1 _ _ _ q9 (@HeckeWeil.Money.payLeaf 1 1 q9)) q374 q371) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTL _ _ _ q378 q379) :) :); (HeckeWeil.Money.refuteLe _ _ q381 :)
                      have q383 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q389 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
                      have q393 := fun (q384 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q385 : HeckeWeil.Money.scale 10000 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q387 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
                        (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q384 :);
                        have q388 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _)))
                        (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q385 :); have q392 := (fun (q386 : HeckeWeil.Money.scale 4 (Real.log
                        (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q390 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                        (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q389 q386 :); have q391 := (HeckeWeil.Money.stepTT _ _ _ q387 (HeckeWeil.Money.stepTT _ _ _ q388 q390) :); (HeckeWeil.Money.crash _ q391 :) :);
                        (HeckeWeil.Money.refuteLt _ _ q392 :)
                      have q394 := HeckeWeil.Money.protectCut _ q393 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                      have q395 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                        (HeckeWeil.Money.Bridge.dyadic _ _ _ q383 2) HeckeWeil.Money.DB.onePos q394
                      have q399 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q7) _ (HeckeWeil.Money.payLeaf 0 1 q8)
                      have q400 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q9) _ q399
                      have q401 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q8) _ (HeckeWeil.Money.payLeaf 1 1 q7)
                      have q402 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q9) _ q401
                      have q407 := fun (q396 : q7 = q8) (q397 : q7 ≤ q9) => have q403 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q400 q402 (HeckeWeil.Money.flipEq _ _ q396) :); have q406 := (fun (q398 : q9 < q8) =>
                        have q404 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q7 q9 q402 (@HeckeWeil.Money.payLeft 1 _ _ _ q9 (@HeckeWeil.Money.payLeaf 1 1 q9)) q397) (@HeckeWeil.Money.payLt 0 _ _ _ q9 q8
                        (@HeckeWeil.Money.payLeft 1 _ _ _ q9 (@HeckeWeil.Money.payLeaf 1 1 q9)) q400 q398) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q403 q404) :) :); (HeckeWeil.Money.refuteLt _ _ q406 :)
                      have q408 := HeckeWeil.Money.NormLemma.ticomm q6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                      have q409 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                      have q410 := HeckeWeil.Money.DB.rpPos _ q6 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                      have q411 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                      have q412 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q6 q6
                        (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q6)))
                      have q413 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q411 q412) (Param.r_eq u.base)
                      have q414 := HeckeWeil.Money.DB.logPosLe _ _ q410 (HeckeWeil.Money.flipEq _ _ q413)
                      have q415 := HeckeWeil.Money.protectCut _ q407 (HeckeWeil.Money.DB.rpLog _ _ _ q408 q409) q414
                      have q420 := fun (q416 : 0 < q9) => have q419 := (fun (q417 : q9 < 0) => HeckeWeil.Money.badPair _ _ q416 (HeckeWeil.Money.relax _ _ q417) :); (HeckeWeil.Money.refuteLt _ _ q419 :)
                      have q421 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                      have q422 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                        (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                      have q423 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q422
                      have q424 := HeckeWeil.Money.NormLemma.tr _ _ _ q423 (@HeckeWeil.Money.NormLemma.ti1' _)
                      have q425 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q424
                      have q426 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q425) (HeckeWeil.Money.NormLemma.rr q6)
                      have q427 := HeckeWeil.Money.Translate.yes _ _ q426 (Param.t_big u.base)
                      have q428 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q427
                      have q429 := HeckeWeil.Money.DB.mulPP _ _ (@HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q383 2) HeckeWeil.Money.DB.onePos q394) q428
                      have q430 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q8) _ _ _ (HeckeWeil.Money.Bridge.right q9) q429 q415
                      have q431 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 q9) (HeckeWeil.Money.protectCut _ q420 q430)
                      have q432 := HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 0 999) q431
                      have q433 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) (HeckeWeil.Money.NormLemma.rr q3)
                      have q434 := HeckeWeil.Money.Translate.yes _ _ q433 (And.left (ParamV.steps_bounds u))
                      have q435 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q434
                      have q436 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ q2 _ q2 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q425)
                        (@HeckeWeil.Money.NormLemma.rr q2)) (@ParamV.y_big u))
                      have q437 := HeckeWeil.Money.DB.mulPP _ _ q435 (HeckeWeil.Money.DB.evenPos _ 40 q436)
                      have q438 := HeckeWeil.Money.stepTL _ _ _ q410 (HeckeWeil.Money.flipEq _ _ q413)
                      have q439 := HeckeWeil.Money.DB.logPosLe _ _ q438 (HeckeWeil.Money.weakenEq _ _ q413)
                      have q440 := HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_eq _ _ _ q23 (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q3 q9)) (@ParamV.g_eq u))
                      have q441 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.rr q2)
                      have q442 := HeckeWeil.Money.Translate.yes _ _ q441 (And.right (ParamV.steps_bounds u))
                      have q443 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
                      have q444 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
                      have q445 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
                      have q446 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                      have q447 := HeckeWeil.Money.NormLemma.tr _ _ _ q444 (HeckeWeil.Money.NormLemma.tr _ _ _ q445 q446)
                      have q448 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) q447
                      have q449 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q448) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
                      have q450 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q449
                      have q451 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
                      have q452 := HeckeWeil.Money.NormLemma.tr _ _ _ q443 (HeckeWeil.Money.NormLemma.tr _ _ _ q450 q451)
                      have q453 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) q452
                      have q454 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) q453
                      have q455 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q454
                      have q456 := HeckeWeil.Money.Translate.yes _ _ q455 (ParamV.y_small u)
                      have q457 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q6)
                      have q458 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q3)
                      have q459 := HeckeWeil.Money.DB.mulNN _ _ q458 (HeckeWeil.Money.DB.evenNN q2 20)
                      have q460 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                      have q461 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 39)
                      have q462 := HeckeWeil.Money.NormLemma.tr _ _ _ q461 (HeckeWeil.Money.NormLemma.rpnat q2 39)
                      have q463 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q2 40) q462
                      have q464 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q463 (HeckeWeil.Money.NormLemma.rr q3)
                      have q465 := HeckeWeil.Money.NormLemma.tr _ _ _ q464 (HeckeWeil.Money.NormLemma.ticomm (q2 ^ 40 :) q3)
                      have q466 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q465 (HeckeWeil.Money.NormLemma.rr (ParamV.g u))
                      have q467 := HeckeWeil.Money.NormLemma.ticomm q16 (ParamV.g u)
                      have q468 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 3 : ℝ) :)
                      have q469 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 2)
                      have q470 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 2
                      have q471 := HeckeWeil.Money.NormLemma.tr _ _ _ q470 (HeckeWeil.Money.NormLemma.qp_pow 9 0 3 999 0 rfl)
                      have q472 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 3) (HeckeWeil.Money.NormLemma.tr _ _ _ q469 q471)
                      have q473 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q472) (HeckeWeil.Money.NormLemma.qp_inv 999 0)
                      have q474 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q473
                      have q475 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 999)
                      have q476 := HeckeWeil.Money.NormLemma.tr _ _ _ q468 (HeckeWeil.Money.NormLemma.tr _ _ _ q474 q475)
                      have q477 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 3) q476
                      have q478 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q13 (@HeckeWeil.Money.NormLemma.co₂ _ q9 q9 _ _ (@HeckeWeil.Money.NormLemma.rr q9) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                        (@HeckeWeil.Money.NormLemma.ticomm q9 _)) q477
                      have q479 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q478 (HeckeWeil.Money.NormLemma.rr q9)
                      have q480 := HeckeWeil.Money.Translate.r_le _ q4 _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q466 q467) q479
                      have q482 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                      have q485 := fun (q1 : (¬q2 ^ 40 * q3 * ParamV.g u ≤ q4 :)) => have q481 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q480 q1) :); have q483 := (HeckeWeil.Money.protectCut _ q368
                        (HeckeWeil.Money.protectCut _ q382) q395 q415 q432 (HeckeWeil.Money.DB.mulLogP _ _ q437) q439 (HeckeWeil.Money.DB.rpLog _ _ _ q408 q409) q440 (HeckeWeil.Money.DB.logPosLe _ _ q435 q442)
                        (HeckeWeil.Money.DB.logPosLe _ _ q436 q456) (HeckeWeil.Money.DB.rpQ _ 0 99999999 q457) (@HeckeWeil.Money.DB.logPosLe _ q2 (@Real.exp_pos _) (@HeckeWeil.Money.Translate.yes _ _
                        (@HeckeWeil.Money.Translate.r_le _ q2 _ q2 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q425) (HeckeWeil.Money.NormLemma.rr q2)) (@ParamV.y_big u))) q459 q460 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
                        (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q481 q458 (@Real.log_exp _) q482 (HeckeWeil.Money.DB.powLog q2 40) :);
                        (HeckeWeil.Money.badPair _ _ q483 (HeckeWeil.Money.protectCut _ q420 q430) :)
                      exact Classical.byContradiction q485))

variable [FlagTheory.{1}] {B : Type} {w : VPlace a.K a.arena.p → ℝ}

def test (s : Ops.Site w B) := testRV s x.q x.l x.e

lemma ready {s : Ops.Site w B} {q : a.arena.Offsets} (prep : a.arena.Prepared q)
    {bill : ℚ → (B → ℝ) → ℝ}
    (h : ∀ {n k} (x : ExperimentV a n k),
      Winnable s.meter x.moves (signalV s x.l)
        (s.leaf (x.test s)) (fun z => bill z s.budget ≤ 21) (targetV u)) :
    ReadyV s q bill := by
  intro n k dim l τ e he bal
  let X (i : Step n k) (w : WordV u n k) := (w i).1.1
  let Z (i : Step n k) (w : WordV u n k) := (w i).1.2
  let b (i : Step n k) (w : WordV u n k) := (w i).2
  choose f ev hf using (fun i => prep e he (τ i.2) _ (X i) (Z i) (b i))
  exact h {
    dim := dim
    l := l
    q := q
    τ := τ
    e := e
    balanced := bal
    switch := f
    ev := ev
    sh i c := a.arena.target q (X i) (b i) (τ i.2) c
    realizes i c := (hf i c).mono (fun _ a => a i) (fun _ _ => rfl)
    allowed i c w := ⟨horizV (q (VPlace.mk w)),rfl⟩
  }

end ExperimentV
end Assembly
end OAI.NumberTheory.ShaFiniteness
