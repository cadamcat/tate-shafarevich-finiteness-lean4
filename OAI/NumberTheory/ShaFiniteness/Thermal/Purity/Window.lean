-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Prediction.Transfer
public import OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Draw
public import OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Local

/-!
## Isolating an inexpensive, diffuse, homogeneous window

Charge both guessing and prediction expense. They must be small
throughout the isolated interval (fresh index chosen *after*
isolation). Thus posterior has no heavy atom. By local homogeneity
we can measure prediction error using this posterior and the *root*
rank.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

open Filter
open scoped Topology

lemma Draw.isolate_fresh {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*} [Fintype ι]
    (d : Draw L ι) (total : d.mass ⊤ = 1)
    (cost : ℕ → Seg L → ℝ) (b : ∀ n, Budget (cost n)) (cheap : ∀ n, cost n ⊤ ≤ 1)
    {fresh : ℕ → Seg L → Prop} (f : ∀ I, ∀ᶠ n in atTop, fresh n I)
    {e : ℝ} (pos : 0 < e) (small : e ≤ 1) :
    ∃ I n, 0 < d.mass I ∧ fresh n I ∧ cost n I ≤ 4 * d.mass I ∧
      ∀ J ≤ I, ∀ i, d.post I i * d.mass J ≤ d.color i J + e * d.mass I := by
  have lim I : ∃ c, Tendsto (fun n => cost n I) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 c) :=
    converges_bounded (.of_forall fun n =>
      ⟨(b n).nn _, ((b n).mono le_top).trans (cheap n)⟩)
  choose c tend using lim
  have bc : Budget c := by
    constructor
    · exact fun I => ge_of_tendsto' (tend I) (fun n => (b n).nn _)
    · intro I x h
      exact le_of_tendsto_of_tendsto' ((tend _).add (tend _)) (tend I) fun n => (b n).split I h
  obtain ⟨I,m,h,t⟩ := d.isolate bc (le_of_tendsto' (tend _) cheap) total pos small
  have h' : c I < 4 * d.mass I := by linarith
  obtain ⟨n,hc,hf⟩ := (((tend I).eventually (ge_mem_nhds h')).and
    ((f I).filter_mono (Ultrafilter.of_le atTop))).exists
  exact ⟨I,n,m,hf,hc,t⟩

namespace Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ)

def mistakes (I) :=
  𝔼 i, localErr (r.ν (some i)) (r.predictor n) (r.signal n i) I

lemma mistakes_budget : Budget (r.mistakes n) where
  nn _ := avg_nn fun _ => localErr_nn ..
  split I _ h := by
    rw [mistakes, mistakes, mistakes, ← Finset.expect_add_distrib]
    exact avg_le fun _ => (localErr_budget ..).split I h

variable [Nonempty ι]

lemma mistakes_top : r.mistakes n ⊤ ≤ 1/p.P^30 := by
  simp only [mistakes, localErr_top]
  exact r.prediction n

/-- Combined cost with guessing resource g. -/
def cost (g : Seg r.Tan → ℝ) (I) := 10 * g I + p.P^20 * r.mistakes n I

omit [Nonempty ι] in
lemma cost_budget {g} (h : Budget g) : Budget (r.cost n g) := by
  have := p.P_pos
  constructor
  · exact fun I => add_nonneg (mul_nonneg (by norm_num) (h.nn _))
      (mul_nonneg (by positivity) ((r.mistakes_budget n).nn _))
  · intro I x hx
    unfold cost
    linear_combination 10 * h.split I hx + p.P^20 * (r.mistakes_budget n).split I hx

set_option maxHeartbeats 4000000 in
lemma cost_top {g} (cheap : g ⊤ ≤ 5 * δ p) : r.cost n g ⊤ ≤ 1 := by
  refine (add_le_add (mul_le_mul_of_nonneg_left cheap (by norm_num))
    (mul_le_mul_of_nonneg_left (r.mistakes_top n) (pow_pos p.P_pos _).le)).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
   let q4 := 10 * (5 * δ p) + Param.P p ^ 20 * (1 / Param.P p ^ 30)
   let q5 : ℝ := Nat.cast (Param.r p)
   let q6 := log q5
   let q7 := q5 ^ 100
   let q8 := log q7
   let q9 := HeckeWeil.Money.scale 300000 q8
   have q10 := HeckeWeil.Money.payRight _ _ _ q9 _ (HeckeWeil.Money.payLeaf 0 10000000 q6)
   have q11 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560010000 (log 1)) _ q10
   let q12 : ℝ := Nat.cast p.t
   let q13 := log (HeckeWeil.Money.NormLemma.qp 1 0) * q12
   let q14 := HeckeWeil.Money.scale 10000000 q13
   let q15 := HeckeWeil.Money.scale 442367076997220002502386989661298674892800010000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q14
   let q16 := q7 ^ 1000
   let q17 := q16⁻¹
   let q18 := HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887103306800 q17
   let q19 := HeckeWeil.Money.NormLemma.qp 49 0 * q17
   let q20 := HeckeWeil.Money.scale 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999393507931789472957799958169682210881357742066136 q19 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let q21 := HeckeWeil.Money.scale 34028236692093846346337460743176821145600000000000000000000000000000000000000000000000000000000000003402823669209384634633746074317682114560000000 1 + q18 + q20
   have q22 := HeckeWeil.Money.payRight _ _ _ q21 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q11)
   let q23 := q7 ^ 30
   let q24 := log q23
   let q25 := HeckeWeil.Money.scale 10000 q24
   let q26 := q23⁻¹
   let q27 := log q26
   let q28 := HeckeWeil.Money.scale 10000 q27
   let q29 := q25 + q28
   let q30 := q7 ^ 20
   let q31 := log q30
   let q32 := HeckeWeil.Money.scale 10000 q31
   let q33 := q26 * q30
   let q34 := log q33
   let q35 := HeckeWeil.Money.scale 10000 q34
   let q36 := q32 + q35
   let q37 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q12)
   let q38 := HeckeWeil.Money.scale 10000000 q37
   let q39 := q38 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q40 := log q13
   let q41 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000000 q40
   let q42 := log q12
   let q43 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000000 q42
   let q44 := q43 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000000 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q45 := q41 + q44
   let q46 := q39 + q45
   let q47 := q29 + q36 + q46
   let q48 := HeckeWeil.Money.scale 0 q6
   let q49 := q9 + q48
   let q50 := q15 + (HeckeWeil.Money.scale 3402823669209384634633746074317682114560010000 (log 1) + q49)
   let q51 := q9 + HeckeWeil.Money.scale 10000000 q6
   let q52 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560010000 (log 1) + q51
   let q53 := q15 + q52
   let q54 := q21 + q53 + q47
   have q55 := HeckeWeil.Money.payScale 100000 100 (q21 + q50 + q47) q54 q6 (HeckeWeil.Money.payLeft _ _ _ q47 _ q22)
   have q56 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560010000 (log 1)) _ (@HeckeWeil.Money.payLeft 100000 q9 _ q48 q8 (@HeckeWeil.Money.payLeaf 300000 100000 q8))
   have q57 := HeckeWeil.Money.payRight _ _ _ q21 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q56)
   have q58 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q5 100)
   have q59 := HeckeWeil.Money.payLe _ _ _ _ _ _ q55 (HeckeWeil.Money.payLeft _ _ _ q47 _ q57) q58
   have q60 := HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887103306800 q17
   have q61 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 34028236692093846346337460743176821145600000000000000000000000000000000000000000000000000000000000003402823669209384634633746074317682114560000000 1) _ q60
   let q62 := q15 + (HeckeWeil.Money.scale 3402823669209384634633746074317682114560010000 (log 1) + (HeckeWeil.Money.scale 400000 q8 + q48))
   have q63 := HeckeWeil.Money.payLeft _ _ _ q62 _ (HeckeWeil.Money.payLeft _ _ _ q20 _ q61)
   let q64 := HeckeWeil.Money.scale 0 q17
   let q65 := HeckeWeil.Money.scale 34028236692093846346337460743176821145600000000000000000000000000000000000000000000000000000000000003402823669209384634633746074317682114560000000 1 + q64
   let q66 := q65 + q20 + q62 + q47
   have q67 := HeckeWeil.Money.payScale 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999393507931789472957799958169682210881357742066136 50 q66 (q21 + q62 + q47) q17
     (HeckeWeil.Money.payLeft _ _ _ q47 _ q63)
   have q68 := HeckeWeil.Money.payLeft _ _ _ q62 _ (@HeckeWeil.Money.payRight 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999393507931789472957799958169682210881357742066136 q20 _ q65 q19
     (@HeckeWeil.Money.payLeft 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999393507931789472957799958169682210881357742066136 _ _ _ q19
     (@HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999393507931789472957799958169682210881357742066136 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999393507931789472957799958169682210881357742066136 q19)))
   let q69 := HeckeWeil.Money.scale 136112946768375385385349842972707284582399999999999999999999999999999999999999999999999999999999998787015863578945915599916339364421762715484132272 q19
   let q70 := q69 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let q71 := q65 + q70
   let q72 := q71 + q62 + q47
   have q73 := HeckeWeil.Money.payScale 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999393507931789472957799958169682210881357742066136 1 q66 q72 q19
     (HeckeWeil.Money.payLeft _ _ _ q47 _ q68)
   have q74 := HeckeWeil.Money.payLe _ _ _ _ _ _ q67 q73 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulScale 49 0 q17))
   have q75 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560010000 (log 1)) _ (@HeckeWeil.Money.payLeft 300000 _ _ q48 q8 (@HeckeWeil.Money.payLeaf 100000 300000 q8))
   have q76 := HeckeWeil.Money.payRight _ _ _ q71 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q75)
   let q77 := q71 + (q15 + (HeckeWeil.Money.scale 3402823669209384634633746074317682114560010000 (log 1) + (HeckeWeil.Money.scale 100000 q8 + q48)))
   have q78 := HeckeWeil.Money.payScale 10000 30 (q77 + q47) q72 q8 (HeckeWeil.Money.payLeft _ _ _ q47 _ q76)
   have q79 := HeckeWeil.Money.payLeft _ _ _ q28 _ (HeckeWeil.Money.payLeaf 10000 10000 q24)
   have q80 := HeckeWeil.Money.payLeft _ _ _ q46 _ (HeckeWeil.Money.payLeft _ _ _ q36 _ q79)
   have q81 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q7 30)
   have q82 := HeckeWeil.Money.payLe _ _ _ _ _ _ q78 (HeckeWeil.Money.payRight _ _ _ q77 _ q80) q81
   let q83 := HeckeWeil.Money.scale 0 q27
   have q84 := HeckeWeil.Money.payRight 10000 q83 q28 (HeckeWeil.Money.scale 20000 q24) q27 (HeckeWeil.Money.payLeaf 0 10000 q27)
   have q85 := HeckeWeil.Money.payLeft _ _ _ q46 _ (HeckeWeil.Money.payLeft _ _ _ q36 _ q84)
   have q86 := HeckeWeil.Money.payLeft _ _ _ q83 _ (HeckeWeil.Money.payLeaf 10000 10000 q24)
   have q87 := HeckeWeil.Money.payLeft _ _ _ q46 _ (HeckeWeil.Money.payLeft _ _ _ q36 _ q86)
   have q88 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q77 _ q87)
   have q89 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q77 _ q85) q88 (@HeckeWeil.Money.weakenEq q27 _ (@log_inv q23))
   have q90 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q59 q74) (HeckeWeil.Money.stepLL _ _ _ q82 q89)
   let q91 := q25 + q83
   have q92 := HeckeWeil.Money.payRight _ _ _ q91 _ (@HeckeWeil.Money.payLeft 10000 _ q32 q35 q31 (@HeckeWeil.Money.payLeaf 0 10000 q31))
   have q93 := HeckeWeil.Money.payRight _ _ _ q77 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q92)
   have q94 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560010000 (log 1)) _ (@HeckeWeil.Money.payLeft 200000 _ q9 q48 q8 (@HeckeWeil.Money.payLeaf 100000 200000 q8))
   have q95 := HeckeWeil.Money.payRight _ _ _ q71 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q94)
   let q96 := HeckeWeil.Money.scale 0 q31
   let q97 := q91 + (q96 + q35)
   let q98 := q97 + q46
   let q99 := q71 + q50 + q98
   have q100 := HeckeWeil.Money.payScale 10000 20 (q77 + q98) q99 q8 (HeckeWeil.Money.payLeft _ _ _ q98 _ q95)
   have q101 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q7 20)
   have q102 := HeckeWeil.Money.payLeft _ _ _ q50 _ (@HeckeWeil.Money.payLeft 34028236692093846346337460743176821145600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q65 q70 _
     (@HeckeWeil.Money.payLeft 34028236692093846346337460743176821145600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q64 _
     (@HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000000 34028236692093846346337460743176821145600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let q103 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000000 1 + q64
   let q104 := q103 + q70
   let q105 := q104 + q50
   let q106 := q105 + q98
   have q107 := HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q106 q99 1
     (HeckeWeil.Money.payLeft _ _ _ q98 _ q102)
   have q108 := HeckeWeil.Money.payLeft _ _ _ q50 _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000000 q70 _ q103 _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000000 _ _ q69 _
     (@HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000000 3402823669209384634633746074317682114560000000 _)))
   have q109 := HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000000 1 q106 (q103 + (q69 + HeckeWeil.Money.scale 6805647338418769269267492148635364229120000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q50 + q98)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q98 _ q108)
   have q110 := HeckeWeil.Money.payLe _ _ _ _ _ _ q107 q109 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q111 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q93 q100 q101) q110
   have q112 := HeckeWeil.Money.payRight _ _ _ q39 _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000000 q44 _ q41 _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000000 _ _ q43 _
     (@HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000000 3402823669209384634633746074317682114560000000 _)))
   have q113 := HeckeWeil.Money.payRight _ _ _ q105 _ (HeckeWeil.Money.payRight _ _ _ q97 _ q112)
   have q114 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q98 _ q108) q113 (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
   have q115 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560010000 3402823669209384634633746074317682114560010000 (log 1)
   have q116 := HeckeWeil.Money.payRight _ _ _ q15 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q115)
   let q117 := q41 + (q43 + HeckeWeil.Money.scale 6805647338418769269267492148635364229120000000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q118 := q97 + (q39 + q117)
   have q119 := HeckeWeil.Money.payLeft _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q104 _ q116)
   have q120 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 3402823669209384634633746074317682114560010000 _) q119 (HeckeWeil.Money.flipEq _ _ log_one)
   have q121 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 442367076997220002502386989661298674892800010000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 10000000 q13)
   let q122 := HeckeWeil.Money.scale 6805647338418769269267492148635364229120020000 (log 1) + q49
   have q123 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q121)
   have q124 := HeckeWeil.Money.payRight _ _ _ q97 _ (@HeckeWeil.Money.payLeft 10000000 q39 _ q117 q37 (@HeckeWeil.Money.payLeft 10000000 q38 _ _ q37 (@HeckeWeil.Money.payLeaf 10000000 10000000 q37)))
   let q125 := HeckeWeil.Money.scale 0 q13
   let q126 := HeckeWeil.Money.scale 442367076997220002502386989661298674892800010000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q125
   let q127 := q104 + (q126 + q122)
   have q128 := HeckeWeil.Money.NormLemma.ticomm q12 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q129 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q130 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q128 q129)
   have q131 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q118 _ q123) (HeckeWeil.Money.payRight _ _ _ q127 _ q124) q130
   have q132 := HeckeWeil.Money.stepLL _ _ _ q114 (HeckeWeil.Money.stepLL _ _ _ q120 q131)
   have q133 := HeckeWeil.Money.stepLL _ _ _ q90 (HeckeWeil.Money.stepLL _ _ _ q111 q132)
   have q134 := HeckeWeil.Money.payRight _ _ _ q96 _ (HeckeWeil.Money.payLeaf 0 10000 q34)
   let q135 := HeckeWeil.Money.scale 20000000 q37
   let q136 := q135 + HeckeWeil.Money.scale 3402823669209384634633746074317682114560000000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q137 := q136 + q117
   have q138 := HeckeWeil.Money.payLeft _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q91 _ q134)
   have q139 := HeckeWeil.Money.payRight _ _ _ q25 _ (HeckeWeil.Money.payLeaf 0 10000 q27)
   let q140 := HeckeWeil.Money.scale 0 q34
   have q141 := HeckeWeil.Money.payLeft _ _ _ (q96 + q140) _ q139
   have q142 := HeckeWeil.Money.payRight _ _ _ q127 _ (HeckeWeil.Money.payLeft _ _ _ q137 _ q141)
   have q143 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payLeaf 0 10000 q31)
   have q144 := HeckeWeil.Money.payRight 10000 (q96 + q140) (q32 + q140) q29 q31 q143
   have q145 := HeckeWeil.Money.payRight _ _ _ q127 _ (HeckeWeil.Money.payLeft _ _ _ q137 _ q144)
   have q146 := HeckeWeil.Money.DB.rpPos _ q12 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q147 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q12)
   have q148 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q147
   have q149 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q148
   have q150 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q149
   have q151 := HeckeWeil.Money.Translate.yes _ _ q150 (Param.r_eq p)
   have q152 := HeckeWeil.Money.stepTL _ _ _ q146 (HeckeWeil.Money.flipEq _ _ q151)
   have q153 := HeckeWeil.Money.DB.evenPos _ 30 (HeckeWeil.Money.DB.evenPos _ 100 q152)
   have q154 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q23) q153
   have q155 := HeckeWeil.Money.DB.evenPos _ 20 (HeckeWeil.Money.DB.evenPos _ 100 q152)
   have q156 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q154 q155)
   have q157 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q127 _ q138) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q142 q145) (HeckeWeil.Money.weakenEq _ _ q156)
   have q158 := HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114560000000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q159 := HeckeWeil.Money.scale 0 q42
   let q160 := q159 + HeckeWeil.Money.scale 6805647338418769269267492148635364229120000000 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q161 := HeckeWeil.Money.payLeft _ _ _ (q41 + q160) _ (HeckeWeil.Money.payRight _ _ _ q135 _ q158)
   let q162 := q29 + (q32 + q140)
   have q163 := HeckeWeil.Money.payRight _ _ _ q127 _ (HeckeWeil.Money.payRight _ _ _ q162 _ q161)
   have q164 := HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114560000000 q42
   have q165 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229120000000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q164
   have q166 := HeckeWeil.Money.payRight _ _ _ q136 _ (HeckeWeil.Money.payRight _ _ _ q41 _ q165)
   have q167 := HeckeWeil.Money.payRight _ _ _ q127 _ (HeckeWeil.Money.payRight _ _ _ q162 _ q166)
   have q168 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000000 3402823669209384634633746074317682114560000000 q40
   let q169 := q135 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q170 := HeckeWeil.Money.payRight _ _ _ q169 _ (HeckeWeil.Money.payLeft _ _ _ q160 _ q168)
   have q171 := HeckeWeil.Money.payRight _ _ _ q127 _ (HeckeWeil.Money.payRight _ _ _ q162 _ q170)
   have q180 := fun (q172 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q173 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
     have q175 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _
     (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q172 :); have q176 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
     (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q173 :);
     have q179 := (fun (q174 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q177 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 138630000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q174) q176 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q175 q177) :) :); (HeckeWeil.Money.refuteLe _ _ q179 :)
   have q181 := HeckeWeil.Money.protectCut _ q180 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q182 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q183 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q182
   have q184 := HeckeWeil.Money.NormLemma.tr _ _ _ q183 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q185 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q184
   have q186 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ q185) (HeckeWeil.Money.NormLemma.rr q12)
   have q187 := HeckeWeil.Money.Translate.yes _ _ q186 (Param.t_big p)
   have q188 := HeckeWeil.Money.DB.mulPP _ _ q181 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q187)
   have q189 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q188)
   have q190 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q163 q167) q171 q189
   have q191 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000000 3402823669209384634633746074317682114560000000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q192 := HeckeWeil.Money.scale 6805647338418769269267492148635364229120000000 q40
   have q193 := HeckeWeil.Money.payRight _ _ _ q192 _ (HeckeWeil.Money.payRight _ _ _ q159 _ q191)
   have q194 := HeckeWeil.Money.payRight _ _ _ q162 _ (HeckeWeil.Money.payRight _ _ _ q169 _ q193)
   have q195 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560000000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q164
   have q196 := HeckeWeil.Money.payRight _ _ _ q169 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q195)
   have q197 := HeckeWeil.Money.payRight _ _ _ q127 _ (HeckeWeil.Money.payRight _ _ _ q162 _ q196)
   have q198 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q127 _ q194) q197 (@HeckeWeil.Money.DB.logPosLe _ q12 (@exp_pos _) q187)
   have q199 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 10000000 10000000 q37)
   let q200 := q192 + q44
   have q201 := HeckeWeil.Money.payRight _ _ _ q162 _ (HeckeWeil.Money.payLeft _ _ _ q200 _ q199)
   have q202 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229120020000 (log 1)) _ q10
   have q203 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payRight _ _ _ q126 _ q202)
   let q204 := q38 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q205 := q162 + (q204 + q200)
   have q206 := HeckeWeil.Money.DB.logPosLe _ _ q146 (HeckeWeil.Money.flipEq _ _ q151)
   have q207 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q127 _ q201) (HeckeWeil.Money.payLeft _ _ _ q205 _ q203) q206
   let q208 := HeckeWeil.Money.scale 6805647338418769269267492148635364229120020000 (log 1) + q51
   let q209 := q126 + q208
   have q210 := HeckeWeil.Money.payLeft _ _ _ q209 _
     (@HeckeWeil.Money.payLeft 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887103306800 q103 _ q70 q17
     (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887103306800 q64 q18 _ q17 q60))
   have q211 := HeckeWeil.Money.DB.evenPos _ 1000 (HeckeWeil.Money.DB.evenPos _ 100 q152)
   have q212 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q16) q211
   have q213 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887103306800 _)
     (HeckeWeil.Money.payLeft _ _ _ q205 _ q210) q212
   have q214 := HeckeWeil.Money.stepLT _ _ _ q198 (HeckeWeil.Money.stepLT _ _ _ q207 q213)
   have q215 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q157 q190) q214
   let q216 := HeckeWeil.Money.scale 0 1 + q18
   let q217 := q216 + q70
   let q218 := HeckeWeil.Money.scale 877928506656021235735506487173961985556480010000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q125 + q208
   let q219 := q217 + q218
   have q220 := HeckeWeil.Money.payRight _ _ _ q219 _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000000 _ _ q162 q40 (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000000 q45 q200 q204 q40
     (@HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000000 q41 q192 q44 q40 q168)))
   have q221 := HeckeWeil.Money.payLeft _ _ _ q218 _ (@HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000000 q216 _ q70 _ (@HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000000 _ _ q18 _
     (@HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114560000000 _)))
   have q222 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q220 (HeckeWeil.Money.payLeft _ _ _ q205 _ q221)
   let q223 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000000 1 + q18 + q70
   have q224 := HeckeWeil.Money.payRight _ _ _ q223 _ (@HeckeWeil.Money.payLeft 435561429658801233233119497512663310663680000000 q126 _ q208 _ (@HeckeWeil.Money.payLeft 435561429658801233233119497512663310663680000000 _ _ q125 _
     (@HeckeWeil.Money.payLeaf 442367076997220002502386989661298674892800010000 435561429658801233233119497512663310663680000000 _)))
   let q225 := q223 + q209 + q205
   have q226 := HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000000 128 q225 (q223 + q218 + q205) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q205 _ q224)
   have q227 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q222 (HeckeWeil.Money.payNeg _ _ _ _ q226)
   let q228 := q162 + (q204 + q45)
   let q229 := q40 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q230 := HeckeWeil.Money.payScale 10000000 340282366920938463463374607431768211456 (q219 + q228) q225 q229 q227
   have q231 := HeckeWeil.Money.payLeft _ _ _ q228 _ (@HeckeWeil.Money.payRight 10000000 q218 _ q217 q13 (@HeckeWeil.Money.payLeft 10000000 _ _ q208 q13 (@HeckeWeil.Money.payRight 10000000 q125 q14 _ q13
     (HeckeWeil.Money.payLeaf 0 10000000 q13))))
   have q232 := HeckeWeil.Money.payLe _ _ _ _ _ _ q230 q231 (@HeckeWeil.Money.Bridge.tangent _ q13 q40 (@HeckeWeil.Money.Bridge.right q13) 128 q188)
   have q233 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560020000 3402823669209384634633746074317682114560000000 (log 1)
   let q234 := HeckeWeil.Money.scale 877928506656021235735506487173961985556480010000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q14
   have q235 := HeckeWeil.Money.payRight _ _ _ q234 _ (HeckeWeil.Money.payLeft _ _ _ q51 _ q233)
   have q236 := HeckeWeil.Money.payLeft _ _ _ q228 _ (HeckeWeil.Money.payRight _ _ _ q217 _ q235)
   have q237 := HeckeWeil.Money.payLeaf 877928506656021235735506487173961985556480010000 6805647338418769269267492148635364229120000000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q238 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560020000 (log 1) + q51
   have q239 := HeckeWeil.Money.payLeft _ _ _ q238 _ (HeckeWeil.Money.payLeft _ _ _ q14 _ q237)
   have q240 := HeckeWeil.Money.payLeft _ _ _ q228 _ (HeckeWeil.Money.payRight _ _ _ q217 _ q239)
   let q241 := HeckeWeil.Money.scale 884734153994440005004773979322597349785600010000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q14
   let q242 := q241 + q238
   let q243 := q217 + q242
   have q244 := HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000000 2 (q217 + (q234 + q238) + q228) (q243 + q228) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q240
   have q245 := HeckeWeil.Money.payRight _ _ _ q243 _ (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000000 _ q46 q162 _ (@HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000000 q204 q39 q45 _
     (@HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000000 _ _ q38 _ q158)))
   have q246 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q251 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 88630000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 2500 1)
   have q256 := fun (q247 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q248 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
     have q250 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _
     (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q247 :); have q253 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
     (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 2500 30715692 _))) q248 :);
     have q255 := (fun (q249 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q252 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 88630000 10000 _))) q251 q249 :); have q254 := (HeckeWeil.Money.stepTT _ _ _ q250 (HeckeWeil.Money.stepTT _ _ _ q252 q253) :); (HeckeWeil.Money.crash _ q254 :) :); (HeckeWeil.Money.refuteLt _ _ q255 :)
   have q257 := HeckeWeil.Money.protectCut _ q256 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q258 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q246 2) HeckeWeil.Money.DB.onePos q257
   have q259 := HeckeWeil.Money.payLe _ _ _ _ _ _ q236 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q244 q245) q258
   have q260 := HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999393507931789472957799958169682210881357742066136 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999393507931789472957799958169682210881357742066136 q19
   have q261 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3402823669209384634633746074317682114560000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q260
   have q262 := HeckeWeil.Money.payLeft _ _ _ q242 _ (HeckeWeil.Money.payRight _ _ _ q216 _ q261)
   let q263 := q162 + q46
   have q264 := HeckeWeil.Money.payScale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678871033068 2 (q216 + q20 + q242 + q263) (q243 + q263) q19
     (HeckeWeil.Money.payLeft _ _ _ q263 _ q262)
   have q265 := HeckeWeil.Money.payLeft _ _ _ q242 _ (@HeckeWeil.Money.payLeft 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678871033068 q216 _ q20 _
     (@HeckeWeil.Money.payLeft 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678871033068 _ _ q18 _
     (@HeckeWeil.Money.payLeaf 0 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678871033068 _)))
   let q267 := log q19
   let q268 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q267
   let q271 := HeckeWeil.Money.scale 2 q19
   have q274 := fun (q266 : q268 < log 1) (q269 : @LT.lt ℝ _ 0 1) => have q273 := (fun (q270 : 1 ≤ q271) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ q271 q268
     (@HeckeWeil.Money.Bridge.dyadic _ q19 q267 (@HeckeWeil.Money.Bridge.right q19) 1) q269 q270) q266 :); (HeckeWeil.Money.refuteLe _ _ q273 :)
   let q280 := log q17
   let q291 := log q16
   let q295 := HeckeWeil.Money.scale 7098368 q291
   have q296 := HeckeWeil.Money.payLeft _ _ _ q295 _ (HeckeWeil.Money.payLeaf 0 709836800000 q6)
   let q297 := HeckeWeil.Money.scale 7098368000 q8
   let q298 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319847612317437 (log 1) + q297
   let q299 := HeckeWeil.Money.scale 709836800000 q13
   let q300 := HeckeWeil.Money.scale 3484491437270409865864955980101306485309440000000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q299
   let q301 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q300
   have q302 := HeckeWeil.Money.payRight _ _ _ q301 _ (HeckeWeil.Money.payRight _ _ _ q298 _ q296)
   let q303 := HeckeWeil.Money.scale 7098368 q280
   let q304 := HeckeWeil.Money.scale 7098368 q267
   let q305 := q303 + q304 + (HeckeWeil.Money.scale 7098368 (log (HeckeWeil.Money.NormLemma.qp 49 0)) + HeckeWeil.Money.scale 14196736 (log (HeckeWeil.Money.NormLemma.qp 4 0)))
   let q306 := HeckeWeil.Money.scale 709836800000 q37
   let q307 := q306 + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319847605219069 (log (log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q308 := HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000 q40
   let q309 := HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000 q42
   let q310 := q309 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q311 := q308 + q310
   let q312 := q307 + q311
   let q313 := q305 + q312
   let q314 := q48 + q295
   let q315 := q298 + q314
   let q316 := q301 + q315
   let q317 := HeckeWeil.Money.scale 709836800000 q6 + q295
   have q318 := HeckeWeil.Money.payScale 7098368000 100 (q316 + q313) (q301 + (q298 + q317) + q313) q6 (HeckeWeil.Money.payLeft _ _ _ q313 _ q302)
   have q319 := HeckeWeil.Money.payRight _ _ _ q301 _ (@HeckeWeil.Money.payLeft 7098368000 q298 _ q314 q8 (@HeckeWeil.Money.payRight 7098368000 q297 _ _ q8 (@HeckeWeil.Money.payLeaf 7098368000 7098368000 q8)))
   have q321 := HeckeWeil.Money.payRight _ _ _ q301 _ (@HeckeWeil.Money.payRight 7098368 q314 _ q298 q291 (@HeckeWeil.Money.payRight 7098368 q295 _ q48 q291 (@HeckeWeil.Money.payLeaf 7098368 7098368 q291)))
   have q323 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (log (HeckeWeil.Money.NormLemma.qp 49 0)) + HeckeWeil.Money.scale 14196736 (log (HeckeWeil.Money.NormLemma.qp 4 0))) _
     (@HeckeWeil.Money.payLeft 7098368 _ q303 q304 q280 (@HeckeWeil.Money.payLeaf 0 7098368 q280))
   have q324 := HeckeWeil.Money.payRight _ _ _ (q301 + (q298 + (q48 + HeckeWeil.Money.scale 14196736 q291))) _ (HeckeWeil.Money.payLeft _ _ _ q312 _ q323)
   have q326 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800000 2415449464315848119017587485406225655616503808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q327 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q326
   have q328 := HeckeWeil.Money.payLeft _ _ _ q315 _ (HeckeWeil.Money.payLeft _ _ _ q300 _ q327)
   let q329 := HeckeWeil.Money.scale 0 q280
   let q330 := q329 + q304
   let q331 := q330 + (HeckeWeil.Money.scale 7098368 (log (HeckeWeil.Money.NormLemma.qp 49 0)) + HeckeWeil.Money.scale 14196736 (log (HeckeWeil.Money.NormLemma.qp 4 0)))
   let q332 := q331 + q312
   let q333 := HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q300
   let q334 := q333 + q315
   let q335 := q334 + q332
   have q336 := HeckeWeil.Money.payScale 241544946431584811901758748540622565561650380800000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q335 (q316 + q332) 1
     (HeckeWeil.Money.payLeft _ _ _ q332 _ q328)
   have q337 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800000 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q338 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000 1) _ q337
   have q339 := HeckeWeil.Money.payLeft _ _ _ q315 _ (HeckeWeil.Money.payLeft _ _ _ q300 _ q338)
   have q340 := HeckeWeil.Money.payScale 241544946431584811901758748540622565561650380800000 1 q335
     (HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000 1 + HeckeWeil.Money.scale 483089892863169623803517497081245131123300761600000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q300 + q315 + q332)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q332 _ q339)
   have q343 := HeckeWeil.Money.payRight _ _ _ q307 _ (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561650380800000 q310 _ q308 _ (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561650380800000 _ _ q309 _
     (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800000 241544946431584811901758748540622565561650380800000 _)))
   have q344 := HeckeWeil.Money.payRight _ _ _ q334 _ (HeckeWeil.Money.payRight _ _ _ q331 _ q343)
   have q346 := HeckeWeil.Money.payRight _ _ _ q333 _ (@HeckeWeil.Money.payLeft 241544946431584811901758748540622565561650387898368 q298 _ q314 _ (@HeckeWeil.Money.payLeft 241544946431584811901758748540622565561650387898368 _ _ q297 _
     (@HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319847612317437 241544946431584811901758748540622565561650387898368 _)))
   let q347 := q308 + (q309 + HeckeWeil.Money.scale 483089892863169623803517497081245131123300761600000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q348 := q307 + q347
   have q349 := HeckeWeil.Money.payLeft _ _ _ (q331 + q348) _ q346
   have q351 := HeckeWeil.Money.payLeaf 0 7098368 (log (HeckeWeil.Money.NormLemma.qp 49 0))
   have q352 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 14196736 (log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q351
   have q353 := HeckeWeil.Money.payLeft _ _ _ q348 _ (HeckeWeil.Money.payRight _ _ _ q330 _ q352)
   let q354 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984956892946673677343482446640945843693881498000215805 (log 1) + q297 + q314
   let q355 := q333 + q354
   have q356 := HeckeWeil.Money.payLeaf 14196736 14196736 (log (HeckeWeil.Money.NormLemma.qp 4 0))
   have q357 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 49 0))) _ q356
   have q358 := HeckeWeil.Money.payLeft _ _ _ q348 _ (HeckeWeil.Money.payRight _ _ _ q330 _ q357)
   let q359 := q330 + (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 49 0)) + HeckeWeil.Money.scale 28393472 (log (HeckeWeil.Money.NormLemma.qp 4 0)))
   let q360 := q359 + q348
   have q361 := HeckeWeil.Money.payScale 7098368 2 (q355 + (q330 + (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 49 0)) + HeckeWeil.Money.scale 14196736 (log (HeckeWeil.Money.NormLemma.qp 4 0))) + q348)) (q355 + q360) (log
     (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q355 _ q358)
   have q362 := HeckeWeil.Money.payLeaf 3484491437270409865864955980101306485309440000000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000000 7098368 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q363 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q299 _ q362)
   have q364 := HeckeWeil.Money.payLeft _ _ _ q360 _ (HeckeWeil.Money.payLeft _ _ _ q354 _ q363)
   have q366 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3484491437270409865864955980101306485309440000000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944007098368 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 709836800000 q13)
   have q367 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q366
   have q368 := HeckeWeil.Money.payLeft _ _ _ q360 _ (HeckeWeil.Money.payLeft _ _ _ q354 _ q367)
   have q369 := HeckeWeil.Money.payRight _ _ _ q359 _ (@HeckeWeil.Money.payLeft 709836800000 q307 _ q347 q37 (@HeckeWeil.Money.payLeft 709836800000 q306 _ _ q37 (@HeckeWeil.Money.payLeaf 709836800000 709836800000 q37)))
   let q370 := HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3484491437270409865864955980101306485309440000000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944007098368
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q125) + q354
   have q372 := HeckeWeil.Money.payRight _ _ _ q329 _ (HeckeWeil.Money.payLeaf 0 7098368 q267)
   have q373 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 49 0)) + HeckeWeil.Money.scale 28393472 (log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q372
   let q374 := HeckeWeil.Money.scale 1419673600000 q37
   let q375 := q374 + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319847605219069 (log (log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q376 := q375 + q347
   have q377 := HeckeWeil.Money.payRight _ _ _ q370 _ (HeckeWeil.Money.payLeft _ _ _ q376 _ q373)
   have q378 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 28393472 (log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q351
   let q379 := HeckeWeil.Money.scale 0 q267
   have q380 := HeckeWeil.Money.payRight _ _ _ (q329 + q379) _ q378
   have q381 := HeckeWeil.Money.payRight _ _ _ q370 _ (HeckeWeil.Money.payLeft _ _ _ q376 _ q380)
   have q382 := HeckeWeil.Money.payLeft _ _ _ q379 _ (HeckeWeil.Money.payLeaf 0 7098368 q280)
   let q383 := q303 + q379
   have q384 := HeckeWeil.Money.payLeft 7098368 (q329 + q379) q383 (HeckeWeil.Money.scale 7098368 (log (HeckeWeil.Money.NormLemma.qp 49 0)) + HeckeWeil.Money.scale 28393472 (log (HeckeWeil.Money.NormLemma.qp 4 0))) q280 q382
   have q385 := HeckeWeil.Money.payRight _ _ _ q370 _ (HeckeWeil.Money.payLeft _ _ _ q376 _ q384)
   have q389 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984473803053810507719678929143864598562758197224419069 241544946431584811901758748540622565561650380800000
     (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q390 := q159 + HeckeWeil.Money.scale 483089892863169623803517497081245131123300761600000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q391 := HeckeWeil.Money.payLeft _ _ _ (q308 + q390) _ (HeckeWeil.Money.payRight _ _ _ q374 _ q389)
   let q392 := q383 + (HeckeWeil.Money.scale 7098368 (log (HeckeWeil.Money.NormLemma.qp 49 0)) + HeckeWeil.Money.scale 28393472 (log (HeckeWeil.Money.NormLemma.qp 4 0)))
   have q393 := HeckeWeil.Money.payRight _ _ _ q370 _ (HeckeWeil.Money.payRight _ _ _ q392 _ q391)
   have q394 := HeckeWeil.Money.payLeaf 0 241544946431584811901758748540622565561650380800000 q42
   have q395 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 483089892863169623803517497081245131123300761600000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q394
   have q396 := HeckeWeil.Money.payRight _ _ _ q375 _ (HeckeWeil.Money.payRight _ _ _ q308 _ q395)
   have q397 := HeckeWeil.Money.payRight _ _ _ q370 _ (HeckeWeil.Money.payRight _ _ _ q392 _ q396)
   have q398 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800000 241544946431584811901758748540622565561650380800000 q40
   let q399 := q374 + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984473803053810507719678929143864598562758197224419069 (log (log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q400 := HeckeWeil.Money.payRight _ _ _ q399 _ (HeckeWeil.Money.payLeft _ _ _ q390 _ q398)
   have q401 := HeckeWeil.Money.payRight _ _ _ q370 _ (HeckeWeil.Money.payRight _ _ _ q392 _ q400)
   have q403 := HeckeWeil.Money.payLeaf 7098368 3484491437270409865864955980101306485309440000000000000000000000000000000000000000000000000000000000348449143727040986586495598010130648530944000000000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q404 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q403)
   let q405 := HeckeWeil.Money.scale 483089892863169623803517497081245131123300761600000 q40
   let q406 := q399 + (q405 + q390)
   let q407 := q392 + q406
   have q408 := HeckeWeil.Money.payLeft _ _ _ q407 _ (HeckeWeil.Money.payLeft _ _ _ q354 _ q404)
   let q409 := HeckeWeil.Money.scale 7098368 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q125
   let q410 := HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q409 + q354 + q407
   have q411 := HeckeWeil.Money.payScale 348449143727040986586495598010130648530944000000000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400000 10000 q410 (q370 + q407) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q408
   have q412 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800000 2415449464315848119017587485406225655616503808000000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800000 1
   have q413 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q412
   have q414 := HeckeWeil.Money.payLeft _ _ _ q354 _ (HeckeWeil.Money.payLeft _ _ _ q409 _ q413)
   let q415 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000000000000000000000000000000000000000000000000000000483089892863169623803517497081245131123300761600000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q409 + q354
   let q416 := q415 + q407
   have q417 := HeckeWeil.Money.payScale 348449143727040986586495598010130648530944000000000000000000000000000000000000000000000000000000000034844914372704098658649559801013064853094400000 6932 q410 q416 1
     (HeckeWeil.Money.payLeft _ _ _ q407 _ q414)
   have q419 := HeckeWeil.Money.payRight _ _ _ q415 _ (@HeckeWeil.Money.payLeft 14196736 _ q392 q406 _ (@HeckeWeil.Money.payRight 14196736 _ _ q383 _ (@HeckeWeil.Money.payRight 14196736 _ _ _ _ q356)))
   let q420 := q383 + (HeckeWeil.Money.scale 7098368 (log (HeckeWeil.Money.NormLemma.qp 49 0)) + HeckeWeil.Money.scale 14196736 (log (HeckeWeil.Money.NormLemma.qp 4 0)))
   let q421 := q420 + q406
   let q422 := q415 + q421
   have q423 := HeckeWeil.Money.payScale 3466 4096 q422 q416 (log (HeckeWeil.Money.NormLemma.qp 4 0)) q419
   have q424 := HeckeWeil.Money.payLeaf 7098368 32965126 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q425 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000000000000000000000000000000000000000000000000000000483089892863169623803517497081245131123300761600000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q424)
   have q426 := HeckeWeil.Money.payLeft _ _ _ q421 _ (HeckeWeil.Money.payLeft _ _ _ q354 _ q425)
   let q427 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000000000000000000000000000000000000000000000000000000483089892863169623803517497081245131123300761600000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 40063494 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q125)
   let q428 := q427 + q354
   have q429 := HeckeWeil.Money.payScale 3466 9511 q422 (q428 + q421) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q426
   have q430 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650380800000 241544946431584811901758748540622565561650380800000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q431 := HeckeWeil.Money.payRight _ _ _ q405 _ (HeckeWeil.Money.payRight _ _ _ q159 _ q430)
   have q432 := HeckeWeil.Money.payRight _ _ _ q420 _ (HeckeWeil.Money.payRight _ _ _ q399 _ q431)
   have q433 := HeckeWeil.Money.payRight _ _ _ q420 _ (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561650380800000 _ _ q399 q42 (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561650380800000 _ q310 q405 q42
     (@HeckeWeil.Money.payLeft 241544946431584811901758748540622565561650380800000 q159 q309 _ q42 q394)))
   have q436 := HeckeWeil.Money.payLeaf 709836800000 709836800000 q37
   have q437 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984473803053810507719678929143864598562758197224419069 (log (log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q436
   let q438 := q405 + q310
   have q439 := HeckeWeil.Money.payRight _ _ _ q420 _ (HeckeWeil.Money.payLeft _ _ _ q438 _ q437)
   have q441 := HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984956892946673677343482446640945843693881497993117437 7098368 (log 1)
   have q442 := HeckeWeil.Money.payLeft _ _ _ q317 _ (HeckeWeil.Money.payLeft _ _ _ q297 _ q441)
   let q443 := q306 + HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984473803053810507719678929143864598562758197224419069 (log (log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q444 := q443 + q438
   let q445 := q420 + q444
   have q446 := HeckeWeil.Money.payLeft _ _ _ q445 _ (HeckeWeil.Money.payRight _ _ _ q427 _ q442)
   have q447 := HeckeWeil.Money.payLeaf 40063494 7098368 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q448 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000000000000000000000000000000000000000000000000000000483089892863169623803517497081245131123300761600000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q447)
   let q449 := HeckeWeil.Money.scale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984956892946673677343482446640945843693881497993117437 (log 1) + q297 + q317
   have q450 := HeckeWeil.Money.payLeft _ _ _ q445 _ (HeckeWeil.Money.payLeft _ _ _ q449 _ q448)
   let q451 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000000000000000000000000000000000000000000000000000000483089892863169623803517497081245131123300761600000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 47161862 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q125) + q449
   have q452 := HeckeWeil.Money.payScale 7098368 1 (q427 + q449 + q445) (q451 + q445) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q450
   have q453 := HeckeWeil.Money.payRight _ _ _ q303 _ (HeckeWeil.Money.payLeaf 0 7098368 q267)
   have q454 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (log (HeckeWeil.Money.NormLemma.qp 49 0)) + HeckeWeil.Money.scale 14196736 (log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q453
   have q455 := HeckeWeil.Money.payRight _ _ _ q451 _ (HeckeWeil.Money.payLeft _ _ _ q444 _ q454)
   let q457 := HeckeWeil.Money.scale 30917753143242855923425119813199688391891248789561862 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q125
   let q458 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q457 + q449
   have q459 := HeckeWeil.Money.payRight _ _ _ q458 _ (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561650380800000 _ q444 q305 q40
     (@HeckeWeil.Money.payRight 241544946431584811901758748540622565561650380800000 q311 q438 q443 q40 (@HeckeWeil.Money.payLeft 241544946431584811901758748540622565561650380800000 q308 q405 q310 q40 q398)))
   have q460 := HeckeWeil.Money.payLeaf 2415449464315848119017587485406225655616503808000000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800000 241544946431584811901758748540622565561650380800000 1
   have q461 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q460
   have q462 := HeckeWeil.Money.payLeft _ _ _ q449 _ (HeckeWeil.Money.payLeft _ _ _ q457 _ q461)
   let q463 := q305 + q444
   have q464 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q459 (HeckeWeil.Money.payLeft _ _ _ q463 _ q462)
   have q465 := HeckeWeil.Money.payLeaf 47161862 30917753143242855923425119813199688391891248742400000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q466 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000000000000000000000000000000000000000000000000000000483089892863169623803517497081245131123300761600000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q465)
   have q467 := HeckeWeil.Money.payLeft _ _ _ q463 _ (HeckeWeil.Money.payLeft _ _ _ q449 _ q466)
   let q468 := q451 + q463
   have q469 := HeckeWeil.Money.payScale 241544946431584811901758748540622565561650380800000 128 q468
     (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000000000000000000000000000000000000000000000000000000483089892863169623803517497081245131123300761600000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q457 + q449 + q463) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q467
   have q470 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q464 (HeckeWeil.Money.payNeg _ _ _ _ q469)
   let q471 := q305 + (q443 + q311)
   have q472 := HeckeWeil.Money.payScale 709836800000 340282366920938463463374607431768211456 (q458 + q471) q468 q229 q470
   have q473 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 30917753143242855923425119813199688391891248789561862 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 709836800000 q13)
   have q474 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q473
   have q475 := HeckeWeil.Money.payLeft _ _ _ q471 _ (HeckeWeil.Money.payLeft _ _ _ q449 _ q474)
   have q476 := HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650387898368 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319847605219069
     (log 1)
   have q477 := HeckeWeil.Money.payLeft _ _ _ q317 _ (HeckeWeil.Money.payLeft _ _ _ q297 _ q476)
   let q478 := HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 30917753143242855923425119813199688391891248789561862 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q299)
   have q479 := HeckeWeil.Money.payLeft _ _ _ q471 _ (HeckeWeil.Money.payRight _ _ _ q478 _ q477)
   have q480 := HeckeWeil.Money.payLeaf 30917753143242855923425119813199688391891248789561862 3484491437270409865864955980101306485309439999999999999999999999999999999999999999999999999999999969430696000484185063161375784810442256639695210438138
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q481 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 2415449464315848119017587485406225655616503808000000000000000000000000000000000000000000000000000000241544946431584811901758748540622565561650380800000 1 + HeckeWeil.Money.scale 241544946431584811901758748540622565561650380800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q299 _ q480)
   let q482 := HeckeWeil.Money.scale 241544946431584811901758748540622565561650387898368 (log 1) + q297 + q317
   have q483 := HeckeWeil.Money.payLeft _ _ _ q471 _ (HeckeWeil.Money.payLeft _ _ _ q482 _ q481)
   let q484 := q301 + q482
   have q485 := HeckeWeil.Money.payScale 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319847605219069 2 (q478 + q482 + q471) (q484 + q471) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q483
   have q486 := HeckeWeil.Money.payRight _ _ _ q305 _
     (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319847605219069 q443 _ q311 _
     (@HeckeWeil.Money.payRight 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319847605219069 _ _ q306 _
     (@HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984473803053810507719678929143864598562758197224419069 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319847605219069 _)))
   have q487 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q485 (HeckeWeil.Money.payRight _ _ _ q484 _ q486)
   have q488 := HeckeWeil.Money.payRight _ _ _ q305 _
     (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984473803053810507719678929143864598562758197224419069 q307 _ q311 _
     (@HeckeWeil.Money.payRight 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984473803053810507719678929143864598562758197224419069 _ _ q306 _
     (@HeckeWeil.Money.payLeaf 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984715348000242092531580687892405221128319847605219069 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984473803053810507719678929143864598562758197224419069 _)))
   have q489 := HeckeWeil.Money.payRight _ _ _ q301 _
     (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984473803053810507719678929143864598562758197224419069 _ q298 q317 _
     (@HeckeWeil.Money.payLeft 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984473803053810507719678929143864598562758197224419069 _ _ q297 _
     (@HeckeWeil.Money.payLeaf 241544946431584811901758748540622565561650387898368 1742245718635204932932477990050653242654719999999999999999999999999999999999999999999999999999999984473803053810507719678929143864598562758197224419069 _)))
   have q497 := fun (q275 : log 1 ≤ HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q276 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q229 ≤ q13)
     (q277 : log (log (HeckeWeil.Money.NormLemma.qp 1 0)) < log 1) (q278 : q40 = log (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q42) (q279 : q267 = log (HeckeWeil.Money.NormLemma.qp 49 0) + q280) (q281 : q37 ≤ q6) (q282 : q37 = q13)
     (q283 : log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q42) (q284 : HeckeWeil.Money.scale 4096 (log
     (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q285 : log (HeckeWeil.Money.NormLemma.qp 49 0) = HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 4 0)) + log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (q286 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q287 : log 1 = 0) (q288 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q289 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q290 : q280 = -q291) (q292 : q291 = HeckeWeil.Money.scale 1000 q8) (q293 : q8 = HeckeWeil.Money.scale 100 q6) => have q320 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q318 (HeckeWeil.Money.payLeft _ _ _ q313 _ q319)
     (HeckeWeil.Money.flipEq _ _ q293) :); have q322 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 7098368 1000 _ _ q8 (HeckeWeil.Money.payLeft _ _ _ q313 _ q319)) (HeckeWeil.Money.payLeft _ _ _ q313 _ q321)
     (HeckeWeil.Money.flipEq _ _ q292) :); have q325 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q324 (@HeckeWeil.Money.payNeg 7098368 _ _ q291 (@HeckeWeil.Money.payLeft 7098368 q316 _ _ q291 q321)) (@HeckeWeil.Money.weakenEq q280 _ q290) :);
     have q341 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q336 q340 (@HeckeWeil.Money.flipEq _ _ q289) :); have q342 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q320 q322) (HeckeWeil.Money.stepLL _ _ _ q325 q341) :);
     have q345 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q332 _ q339) q344 (@HeckeWeil.Money.flipEq _ _ q288) :); have q350 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 241544946431584811901758748540622565561650387898368 _) q349 (HeckeWeil.Money.flipEq _ _ q287) :); have q365 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q355 _ q353)
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q361 q364) (@HeckeWeil.Money.weakenEq _ _ q285) :); have q371 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q368 (HeckeWeil.Money.payRight _ _ _ q370 _ q369) (HeckeWeil.Money.flipEq _ _ q282) :);
     have q386 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q377 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q381 q385) (@HeckeWeil.Money.weakenEq q267 _ q279) :); have q387 := (HeckeWeil.Money.stepLL _ _ _ q365
     (HeckeWeil.Money.stepLL _ _ _ q371 q386) :); have q388 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q345 q350) q387 :); have q402 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q393 q397) q401 (@HeckeWeil.Money.flipEq q40 _ q278) :); have q418 := (HeckeWeil.Money.stepLT _ _ _ q402 (HeckeWeil.Money.payLt _ _ _ _ _ _ q411 q417 q286) :);
     have q434 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q428 _ q432) (HeckeWeil.Money.payRight _ _ _ q428 _ q433) q283 :); have q435 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q423 q429 q284) q434 :); have q440 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q428 _ q439) (@HeckeWeil.Money.payLeft 709836800000 q428 _ _ q6
     (@HeckeWeil.Money.payRight 709836800000 q354 _ q427 q6 (@HeckeWeil.Money.payRight 709836800000 q314 q317 _ q6 q296))) q281 :); have q490 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q484 _ q488)
     (HeckeWeil.Money.payLeft _ _ _ q313 _ q489) q277 :); have q491 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q479 q487 q275) q490 :); have q492 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q472 q475 q276) q491 :); have q496 := (fun (q294 : log 1 ≤ q268) => have q456 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q446 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q452 q455) q294 :);
     have q493 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q440 q456) q492 :); have q494 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q418 q435) q493 :); have q495 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q342 q388) q494 :); (HeckeWeil.Money.crash _ q495 :) :); (HeckeWeil.Money.refuteLe _ _ q496 :)
   have q506 := fun (q498 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q499 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
     have q501 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _
     (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q498 :); have q502 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _
     (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 21274308 _))) q499 :);
     have q505 := (fun (q500 : 1 ≤ log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q503 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 10000 _))
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 61370000 10000 _)) q500) q502 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q501 q503) :) :); (HeckeWeil.Money.refuteLe _ _ q505 :)
   have q507 := HeckeWeil.Money.protectCut _ q506 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q508 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q246 _ _ _ (HeckeWeil.Money.Bridge.right 1) q181 q507
   have q509 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 49 0 q17) q212
   have q510 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
   have q511 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q512 := HeckeWeil.Money.protectCut _ q497 q258 (@HeckeWeil.Money.Bridge.tangent _ q13 q40 (@HeckeWeil.Money.Bridge.right q13) 128 q188) q508 (HeckeWeil.Money.DB.mulLogP _ _ q188) (HeckeWeil.Money.DB.mulLogP _ _ q509) q206
     (HeckeWeil.Money.DB.rpLog _ _ _ q128 q129) (@HeckeWeil.Money.DB.logPosLe _ q12 (@exp_pos _) q187) q510 (HeckeWeil.Money.LogConst.splitLog 49 4 2 1 rfl) HeckeWeil.Money.LogConst.upper log_one (@log_exp _) q511 (log_inv q16)
     (HeckeWeil.Money.DB.powLog q7 1000) (HeckeWeil.Money.DB.powLog q5 100)
   have q513 := HeckeWeil.Money.protectCut _ q274 q512 HeckeWeil.Money.DB.onePos
   have q514 := HeckeWeil.Money.payLt _ _ _ _ _ _ q264 (HeckeWeil.Money.payLeft _ _ _ q263 _ q265) q513
   have q515 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560010000 10000 (log 1)
   have q516 := HeckeWeil.Money.payRight _ _ _ q241 _ (HeckeWeil.Money.payLeft _ _ _ q51 _ q515)
   let q517 := HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678871033068 1 + q18 + q20
   have q518 := HeckeWeil.Money.payLeft _ _ _ q263 _ (HeckeWeil.Money.payRight _ _ _ q517 _ q516)
   have q519 := HeckeWeil.Money.payRight _ _ _ q517 _ (@HeckeWeil.Money.payLeft 10000 q241 _ q52 _ (@HeckeWeil.Money.payLeft 10000 _ _ q14 _ (@HeckeWeil.Money.payLeaf 884734153994440005004773979322597349785600010000 10000 _)))
   let q520 := q517 + (HeckeWeil.Money.scale 884734153994440005004773979322597349785600020000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q14 + q52)
   have q521 := HeckeWeil.Money.payScale 10000 1 (q517 + (q241 + q52) + q263) (q520 + q263) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q263 _ q519)
   have q522 := HeckeWeil.Money.payRight _ _ _ q520 _ (@HeckeWeil.Money.payLeft 10000 q162 _ q46 q34 (@HeckeWeil.Money.payRight 10000 _ q36 q29 q34 (@HeckeWeil.Money.payRight 10000 q140 q35 q32 q34 (HeckeWeil.Money.payLeaf 0 10000 q34))))
   let q524 := q19 + q33
   let q528 := HeckeWeil.Money.scale 2 q33
   have q529 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1) _ (HeckeWeil.Money.payLeaf 2 2 q19)
   let q530 := HeckeWeil.Money.scale 0 q524
   have q531 := HeckeWeil.Money.payLeft _ _ _ (q528 + q530) _ q529
   have q532 := HeckeWeil.Money.payLeft _ _ _ q530 _ (HeckeWeil.Money.payLeaf 2 2 q33)
   let q533 := HeckeWeil.Money.scale 4 q19
   have q534 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1 + q533) _ q532
   have q536 := HeckeWeil.Money.payLeft _ _ _ q533 _ (HeckeWeil.Money.payLeaf 0 2 1)
   let q537 := HeckeWeil.Money.scale 0 1 + q533
   let q538 := HeckeWeil.Money.scale 4 q33
   have q539 := HeckeWeil.Money.payLeft 2 q537 (HeckeWeil.Money.scale 2 1 + q533) (q538 + q530) 1 q536
   have q540 := HeckeWeil.Money.payRight _ _ _ q538 _ (HeckeWeil.Money.payLeaf 0 2 q524)
   let q542 := HeckeWeil.Money.scale 2 q524
   let q543 := q538 + q542
   have q544 := HeckeWeil.Money.payScale 1 2 (HeckeWeil.Money.scale 0 1 + q271 + q543) (q537 + q543) q19 (@HeckeWeil.Money.payLeft 2 _ q537 _ q19 (@HeckeWeil.Money.payRight 2 q271 q533 _ q19 (HeckeWeil.Money.payLeaf 2 2 q19)))
   have q545 := HeckeWeil.Money.payLeft _ _ _ q271 _ (HeckeWeil.Money.payLeaf 0 1 1)
   have q550 := fun (q523 : q524 = q524) (q525 : 1 < q524) (q526 : q271 < 1) => have q535 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q524 (@HeckeWeil.Money.payRight 2 _ _ q528 q524
     (@HeckeWeil.Money.payLeaf 0 2 q524))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q531 q534) (HeckeWeil.Money.weakenEq _ _ q523) :); have q541 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q539 (HeckeWeil.Money.payRight _ _ _ q537 _ q540) q525 :);
     have q546 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q544 (HeckeWeil.Money.payLeft _ _ _ q543 _ q545) q526 :); have q549 := (fun (q527 : q528 < 1) => have q547 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q33
     (@HeckeWeil.Money.payRight 2 _ q543 _ q33 (@HeckeWeil.Money.payLeft 2 q528 q538 q542 q33 (HeckeWeil.Money.payLeaf 2 2 q33)))) (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q271 _
     (@HeckeWeil.Money.payLeaf 1 1 _))) q527 :); have q548 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q535 q541) (HeckeWeil.Money.stepTT _ _ _ q546 q547) :); (HeckeWeil.Money.crash _ q548 :) :);
     (HeckeWeil.Money.refuteLt _ _ q549 :)
   have q551 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 1000)
   have q552 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q553 := HeckeWeil.Money.NormLemma.tr _ _ _ q552 (HeckeWeil.Money.NormLemma.rpnat q5 99)
   have q554 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q553
   have q555 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q554 (HeckeWeil.Money.NormLemma.qp_nat 999)
   have q556 := HeckeWeil.Money.NormLemma.tr _ _ _ q555 (HeckeWeil.Money.NormLemma.rpnat q7 999)
   let q557 := Param.X p ^ 100
   have q558 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q557 (Nat.cast (OfNat.ofNat (nat_lit 1000)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 1000) q556
   have q559 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q558)
   have q560 := HeckeWeil.Money.NormLemma.tr _ _ _ q559 (HeckeWeil.Money.NormLemma.ti1' q17)
   have q561 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 4) (HeckeWeil.Money.NormLemma.tr _ _ _ q551 q560)
   have q562 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) q561
   have q563 := HeckeWeil.Money.NormLemma.tr _ _ _ q562 (@HeckeWeil.Money.NormLemma.tr _ _ q19 (@HeckeWeil.Money.NormLemma.tiass' _ _ q17) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q17 q17 (@HeckeWeil.Money.NormLemma.qp_mul 9 0 4 0 49 0 rfl)
     (@HeckeWeil.Money.NormLemma.rr q17)))
   have q564 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q557 (Nat.cast (OfNat.ofNat (nat_lit 20)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 20) (@HeckeWeil.Money.NormLemma.tr _ _ q30
     (@HeckeWeil.Money.NormLemma.co₂ _ q557 q7 _ _ q554 (@HeckeWeil.Money.NormLemma.qp_nat 19)) (@HeckeWeil.Money.NormLemma.rpnat q7 19))
   have q565 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 30)
   have q566 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q557 (Nat.cast (OfNat.ofNat (nat_lit 30)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 30) (@HeckeWeil.Money.NormLemma.tr _ _ q23
     (@HeckeWeil.Money.NormLemma.co₂ _ q557 q7 _ _ q554 (@HeckeWeil.Money.NormLemma.qp_nat 29)) (@HeckeWeil.Money.NormLemma.rpnat q7 29))
   have q567 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q566)
   have q568 := HeckeWeil.Money.NormLemma.tr _ _ _ q567 (HeckeWeil.Money.NormLemma.ti1' q26)
   have q569 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q564 (HeckeWeil.Money.NormLemma.tr _ _ _ q565 q568)
   have q570 := HeckeWeil.Money.NormLemma.tr _ _ _ q569 (HeckeWeil.Money.NormLemma.ticomm q30 q26)
   have q571 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q563 q570
   have q572 := HeckeWeil.Money.Translate.r_le q4 _ _ _ q571 (HeckeWeil.Money.NormLemma.rr 1)
   have q577 := HeckeWeil.Money.payRight _ _ _ q517 _ (@HeckeWeil.Money.payLeft 442367076997220002502386989661298674892800010000 q15 _ q52 _ (@HeckeWeil.Money.payLeft 442367076997220002502386989661298674892800010000 _ _ q14 _
     (@HeckeWeil.Money.payLeaf 442367076997220002502386989661298674892800010000 442367076997220002502386989661298674892800010000 _)))
   let q578 := q517 + q53 + q47
   have q579 := HeckeWeil.Money.payScale 44236707699722000250238698966129867489280001 10000 q578 (q520 + q47) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q47 _ q577)
   have q580 := HeckeWeil.Money.payLeaf 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678871033068 306648857774472905734654661233212241435688966932 1
   have q581 := HeckeWeil.Money.payLeft _ _ _ q20 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q580)
   have q582 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q581)
   have q583 := HeckeWeil.Money.payScale 44236707699722000250238698966129867489280001 6932 q578 q54 1 q582
   have q584 := HeckeWeil.Money.payLt _ _ _ _ _ _ q579 q583 HeckeWeil.Money.LogConst.upper
   have q588 := fun (q1 : ¬q4 ≤ 1) => have q573 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q572 q1) :); have q574 := (HeckeWeil.Money.protectCut _ q550 (HeckeWeil.Money.NormLemma.rr q524) q573 q513 :);
     have q575 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ q528 _ (@HeckeWeil.Money.Bridge.dyadic _ q33 q34 (@HeckeWeil.Money.Bridge.right q33) 1) HeckeWeil.Money.DB.onePos q574 :);
     have q576 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q518 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q521 q522) q575 :); have q585 := (HeckeWeil.Money.stepTT _ _ _ q514 (HeckeWeil.Money.stepLT _ _ _ q576 q584) :);
     have q586 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q232 q259) q585 :); have q587 := (HeckeWeil.Money.stepLT _ _ _ q133 (HeckeWeil.Money.stepTT _ _ _ q215 q586) :); (HeckeWeil.Money.crash _ q587 :)
   exact Classical.byContradiction q588)

def draw : Draw r.Tan ι where
  color i I := I.d (r.ν (some i)) / N ι
  nn i I := div_nonneg (I.d_nonneg (r.ν _).mono) (N_pos ι).le
  split i I _ h := by rw [← add_div, I.d_split]

lemma mass (I) : r.draw.mass I = I.d (r.ν none) := by
  change (∑ i, I.d (r.ν (some i)) / N ι) = _
  rw [← Finset.sum_div, ← N_mul_avg, d_avg, mul_div_cancel_left₀ _ (N_pos ι).ne']


lemma draw_total : r.draw.mass ⊤ = 1 := by
  simp [mass, Seg.d, Seg.top_fst, Seg.top_snd]

def err (I) (i) :=
  localErr (r.ν none) (r.predictor n) (r.signal n i) I

lemma transfer_error {I} {t}
    (h : ∀ J ≤ I, ∀ i, r.draw.post I i * r.draw.mass J ≤ r.draw.color i J + t) :
    (∑ i, r.draw.post I i * r.err n I i) ≤ r.mistakes n I + N ι * (4*M p * t) := by
  simp only [r.mass] at h
  refine (Finset.sum_le_sum fun i _ => localErr_change (r.ν none) I
    (r.model_box n (steps p)) (r.signal_box n i) (r.ν (some i)) (fun J s => h J s i)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← N_mul_avg,
    mul_div_cancel_left₀ _ (N_pos ι).ne', ← N_mul_avg, Fintype.expect_const]
  rfl

set_option maxHeartbeats 4000000 in
theorem window : ∃ I n, 0 < r.draw.mass I ∧ r.Early n I ∧
    (∀ i, r.draw.post I i ≤ 1/2) ∧
    (∑ i, r.draw.post I i * r.err n I i) ≤ 1/p.P^19 * r.draw.mass I := by
  have hp := p.P_pos
  have hn : 1 ≤ N ι := by unfold N; exact_mod_cast Fintype.card_pos
  have := N_pos ι
  have eplus : 0 < δ p / N ι := div_pos (δ_pos p) this
  obtain ⟨g,b,q,guess⟩ := r.guess r.aux_small
  obtain ⟨I,n,m,f,c,t⟩ := r.draw.isolate_fresh r.draw_total _
    (fun n => r.cost_budget n b) (fun n => r.cost_top n q)
    r.eventually_early eplus (by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qqi1 _ _ _
                                  let qq2 := (N ι)⁻¹
                                  let qq3 := log qq2
                                  let qq4 : ℝ := Nat.cast (Param.r p)
                                  let qq5 := qq4 ^ 100
                                  let qq6 := HeckeWeil.Money.scale 1000 (log qq5)
                                  let qq7 := HeckeWeil.Money.scale 1 (log (N ι)) + qq6
                                  have qq8 := HeckeWeil.Money.payLeft _ _ _ qq7 _ (HeckeWeil.Money.payLeaf 0 1 qq3)
                                  let qq9 : ℝ := Nat.cast p.t
                                  let qq10 := log (HeckeWeil.Money.NormLemma.qp 1 0) * qq9
                                  let qq11 := HeckeWeil.Money.scale 100000 qq10
                                  let qq12 := qq11 + HeckeWeil.Money.scale 2 (log 1)
                                  let qq13 := log qq4
                                  let qq14 := log (qq5 ^ 1000)
                                  let qq15 := HeckeWeil.Money.scale 1 qq14
                                  let qq16 := (qq5 ^ 1000)⁻¹
                                  let qq17 := log qq16
                                  let qq18 := HeckeWeil.Money.scale 1 qq17
                                  let qq19 := log (qq2 * qq16)
                                  let qq20 := HeckeWeil.Money.scale 1 qq19
                                  let qq21 := HeckeWeil.Money.scale 100000 (log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq9))
                                  let qq22 := qq20 + qq21
                                  let qq23 := qq18 + qq22
                                  let qq24 := HeckeWeil.Money.scale 100000 qq13 + qq15 + qq23
                                  have qq25 := HeckeWeil.Money.payLeft _ _ _ qq24 _ (HeckeWeil.Money.payRight _ _ _ qq12 _ qq8)
                                  have qq26 := HeckeWeil.Money.payLeft _ _ _ qq6 _ (HeckeWeil.Money.payLeaf 0 1 (log (N ι)))
                                  let qq27 := HeckeWeil.Money.scale 0 qq3
                                  have qq28 := HeckeWeil.Money.payRight _ _ _ qq12 _ (HeckeWeil.Money.payRight _ _ _ qq27 _ qq26)
                                  have qq29 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq24 _ qq28)
                                  have qq30 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq25 qq29 (HeckeWeil.Money.weakenEq _ _ (log_inv (N ι)))
                                  have qq31 := HeckeWeil.Money.payLeft _ _ _ qq15 _ (HeckeWeil.Money.payLeaf 0 100000 qq13)
                                  let qq32 := HeckeWeil.Money.scale 0 (log (N ι)) + qq6
                                  let qq33 := qq27 + qq32
                                  let qq34 := qq12 + qq33
                                  have qq35 := HeckeWeil.Money.payRight _ _ _ qq34 _ (HeckeWeil.Money.payLeft _ _ _ qq23 _ qq31)
                                  let qq36 := HeckeWeil.Money.scale 0 qq13
                                  let qq37 := qq36 + qq15
                                  let qq38 := qq37 + qq23
                                  have qq39 := HeckeWeil.Money.payScale 1000 100 (qq34 + qq38) (qq34 + qq24) qq13 qq35
                                  have qq40 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (N ι))) _ (HeckeWeil.Money.payLeaf 1000 1000 (log qq5))
                                  have qq41 := HeckeWeil.Money.payRight _ _ _ qq12 _ (HeckeWeil.Money.payRight _ _ _ qq27 _ qq40)
                                  have qq42 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq4 100)
                                  have qq43 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq39 (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq41) qq42
                                  have qq44 := HeckeWeil.Money.payRight _ _ _ qq34 _ (@HeckeWeil.Money.payLeft 1 qq37 _ qq23 qq14 (@HeckeWeil.Money.payRight 1 qq15 _ qq36 qq14 (@HeckeWeil.Money.payLeaf 1 1 qq14)))
                                  have qq45 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq5 1000)
                                  have qq46 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 1000 _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq38 _ qq41)) qq44 qq45
                                  have qq47 := HeckeWeil.Money.payRight _ _ _ (qq36 + HeckeWeil.Money.scale 2 qq14) _ (@HeckeWeil.Money.payLeft 1 _ qq18 qq22 qq17 (@HeckeWeil.Money.payLeaf 0 1 qq17))
                                  have qq48 := HeckeWeil.Money.payRight _ _ _ qq36 _ (HeckeWeil.Money.payLeaf 1 1 qq14)
                                  let qq49 := HeckeWeil.Money.scale 0 qq17
                                  let qq50 := qq49 + qq22
                                  have qq51 := HeckeWeil.Money.payRight _ _ _ qq34 _ (HeckeWeil.Money.payLeft _ _ _ qq50 _ qq48)
                                  have qq52 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq34 _ qq47) (HeckeWeil.Money.payNeg _ _ _ _ qq51) (@HeckeWeil.Money.weakenEq qq17 _ (@log_inv _))
                                  have qq53 := HeckeWeil.Money.payLeft _ _ _ (qq37 + qq50) _ (@HeckeWeil.Money.payLeft 2 qq12 _ qq33 _ (@HeckeWeil.Money.payRight 2 _ _ qq11 _ (@HeckeWeil.Money.payLeaf 2 2 _)))
                                  have qq54 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 2 _) qq53 (HeckeWeil.Money.flipEq _ _ log_one)
                                  have qq55 := HeckeWeil.Money.stepLL _ _ _ qq46 (HeckeWeil.Money.stepLL _ _ _ qq52 qq54)
                                  have qq56 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq30 qq43) qq55
                                  have qq57 := HeckeWeil.Money.payRight _ _ _ qq37 _ (@HeckeWeil.Money.payRight 1 _ qq22 qq49 qq19 (@HeckeWeil.Money.payLeft 1 _ qq20 qq21 qq19 (@HeckeWeil.Money.payLeaf 0 1 qq19)))
                                  let qq58 := qq11 + HeckeWeil.Money.scale 4 (log 1)
                                  have qq59 := HeckeWeil.Money.payRight _ _ _ (qq58 + qq33) _ qq57
                                  let qq60 := HeckeWeil.Money.scale 0 qq19
                                  let qq61 := qq60 + qq21
                                  have qq62 := HeckeWeil.Money.payLeft 1 qq49 qq18 qq61 qq17 (HeckeWeil.Money.payLeaf 0 1 qq17)
                                  let qq63 := HeckeWeil.Money.scale 1 qq3 + qq32
                                  have qq64 := HeckeWeil.Money.payRight _ _ _ (qq58 + qq63) _ (HeckeWeil.Money.payRight _ _ _ qq37 _ qq62)
                                  have qq65 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ qq3 (@HeckeWeil.Money.payRight 1 qq33 _ qq58 qq3 (@HeckeWeil.Money.payLeft 1 qq27 _ qq32 qq3
                                    (HeckeWeil.Money.payLeaf 0 1 qq3)))) qq64
                                  have qq66 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 1000)
                                  have qq67 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                  have qq68 := HeckeWeil.Money.NormLemma.tr _ _ _ qq67 (HeckeWeil.Money.NormLemma.rpnat qq4 99)
                                  have qq69 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) qq68
                                  have qq70 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq69 (HeckeWeil.Money.NormLemma.qp_nat 999)
                                  have qq71 := HeckeWeil.Money.NormLemma.tr _ _ _ qq70 (HeckeWeil.Money.NormLemma.rpnat qq5 999)
                                  have qq72 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X p ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 1000)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 1000) qq71
                                  have qq73 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq72)
                                  have qq74 := HeckeWeil.Money.NormLemma.tr _ _ _ qq73 (HeckeWeil.Money.NormLemma.ti1' qq16)
                                  have qq75 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq66 qq74) (HeckeWeil.Money.NormLemma.rr qq2)
                                  have qq76 := HeckeWeil.Money.NormLemma.tr _ _ _ qq75 (HeckeWeil.Money.NormLemma.ticomm qq16 qq2)
                                  have qq77 := HeckeWeil.Money.NormLemma.tr _ (1 / Param.P p ^ 1000 * qq2) _ (HeckeWeil.Money.Translate.rdiv (δ p) (N ι)) qq76
                                  have qq78 := HeckeWeil.Money.Translate.r_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) qq77
                                  have qq79 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.Translate.yes _ _ qq78 eplus)
                                  have qq80 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq59 qq65 (HeckeWeil.Money.weakenEq _ _ qq79)
                                  have qq81 := HeckeWeil.Money.payLeft _ _ _ (qq37 + (qq18 + qq61)) _ (@HeckeWeil.Money.payLeft 100000 _ qq58 qq63 qq10 (@HeckeWeil.Money.payLeft 100000 _ qq11 _ qq10
                                    (@HeckeWeil.Money.payLeaf 0 100000 qq10)))
                                  have qq82 := HeckeWeil.Money.payRight _ _ _ qq37 _ (@HeckeWeil.Money.payRight 100000 qq61 _ qq18 _ (@HeckeWeil.Money.payRight 100000 qq21 _ qq60 _ (@HeckeWeil.Money.payLeaf 100000 100000 _)))
                                  let qq83 := HeckeWeil.Money.scale 0 qq10
                                  have qq84 := HeckeWeil.Money.payRight _ _ _ (qq83 + HeckeWeil.Money.scale 4 (log 1) + qq63) _ qq82
                                  have qq85 := HeckeWeil.Money.NormLemma.ticomm qq9 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                  have qq86 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                  have qq87 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ qq85 qq86)
                                  have qq88 := HeckeWeil.Money.payRight _ _ _ qq83 _ (HeckeWeil.Money.payLeaf 3 1 (log 1))
                                  let qq89 := HeckeWeil.Money.scale 200000 (log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq9))
                                  have qq90 := HeckeWeil.Money.payLeft _ _ _ (qq37 + (qq18 + (qq60 + qq89))) _ (HeckeWeil.Money.payLeft _ _ _ qq63 _ qq88)
                                  have qq91 := HeckeWeil.Money.payRight _ _ _ qq37 _ (@HeckeWeil.Money.payRight 1 _ _ qq18 qq19 (@HeckeWeil.Money.payLeft 1 qq60 qq20 qq89 qq19 (@HeckeWeil.Money.payLeaf 0 1 qq19)))
                                  have qq92 := HeckeWeil.Money.payRight _ _ _ (qq83 + HeckeWeil.Money.scale 3 (log 1) + qq63) _ qq91
                                  have qq95 := HeckeWeil.Money.payRight _ _ _ qq83 _ (HeckeWeil.Money.payLeaf 2 1 (log 1))
                                  let qq96 := qq37 + (qq18 + (qq20 + qq89))
                                  have qq97 := HeckeWeil.Money.payLeft _ _ _ qq96 _ (HeckeWeil.Money.payLeft _ _ _ qq63 _ qq95)
                                  have qq98 := HeckeWeil.Money.DB.logPosLe _ _ HeckeWeil.Money.DB.onePos hn
                                  have qq99 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq97 (@HeckeWeil.Money.payLeft 1 _ _ qq96 _ (@HeckeWeil.Money.payRight 1 qq63 _ _ _ (@HeckeWeil.Money.payRight 1 qq32 qq7 _ _ qq26))) qq98
                                  have qq100 := HeckeWeil.Money.payRight _ _ _ qq37 _ (@HeckeWeil.Money.payRight 100000 qq22 _ qq18 _ (@HeckeWeil.Money.payRight 100000 qq21 qq89 qq20 _ (@HeckeWeil.Money.payLeaf 100000 100000 _)))
                                  let qq101 := qq83 + HeckeWeil.Money.scale 2 (log 1)
                                  let qq102 := HeckeWeil.Money.scale 1 qq3 + qq7
                                  let qq103 := qq101 + qq102
                                  have qq104 := HeckeWeil.Money.payRight _ _ _ qq103 _ (HeckeWeil.Money.payLeft _ _ _ qq23 _ qq31)
                                  have qq105 := HeckeWeil.Money.DB.rpPos _ qq9 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                  have qq106 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq9)
                                  have qq107 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) qq106
                                  have qq108 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) qq107
                                  have qq109 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq108
                                  have qq110 := HeckeWeil.Money.Translate.yes _ _ qq109 (Param.r_eq p)
                                  have qq111 := HeckeWeil.Money.DB.logPosLe _ _ qq105 (HeckeWeil.Money.flipEq _ _ qq110)
                                  have qq112 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq103 _ qq100) qq104 qq111
                                  have qq113 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (log 1)) _ (HeckeWeil.Money.payLeaf 0 100000 qq10)
                                  have qq114 := HeckeWeil.Money.payLeft 100000 qq103 (qq12 + qq102) qq24 qq10 (HeckeWeil.Money.payLeft _ _ _ qq102 _ qq113)
                                  have qq123 := fun (qq115 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq116 : HeckeWeil.Money.scale 10000 (log
                                    (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq118 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                    (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                    (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq115 :); have qq119 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                    (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq116 :);
                                    have qq122 := (fun (qq117 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq120 := (HeckeWeil.Money.stepTL _ _ _ qq119 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                    (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq117) :); (HeckeWeil.Money.crash _
                                    (HeckeWeil.Money.stepTT _ _ _ qq118 qq120) :) :); (HeckeWeil.Money.refuteLe _ _ qq122 :)
                                  have qq124 := HeckeWeil.Money.protectCut _ qq123 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                  have qq125 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                  have qq126 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                                    (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                    (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                  have qq127 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq126
                                  have qq128 := HeckeWeil.Money.NormLemma.tr _ _ _ qq127 (@HeckeWeil.Money.NormLemma.ti1' _)
                                  have qq129 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq128
                                  have qq130 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ qq129) (HeckeWeil.Money.NormLemma.rr qq9)
                                  have qq131 := HeckeWeil.Money.Translate.yes _ _ qq130 (Param.t_big p)
                                  have qq132 := HeckeWeil.Money.DB.mulPP _ _ qq124 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) qq131)
                                  have qq133 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 100000 _) qq114 qq132
                                  have qq134 := HeckeWeil.Money.stepLT _ _ _ qq99 (HeckeWeil.Money.stepLT _ _ _ qq112 qq133)
                                  have qq137 := fun (qq1 : ¬δ p / N ι ≤ 1) => have qq93 := (HeckeWeil.Money.DB.logPosLt _ _ HeckeWeil.Money.DB.onePos (@HeckeWeil.Money.refuteLe _ _ (@HeckeWeil.Money.Translate.no _ _
                                    (@HeckeWeil.Money.Translate.r_le _ _ _ _ qq77 (HeckeWeil.Money.NormLemma.rr 1)) qq1)) :); have qq94 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ qq81 qq84 qq87)
                                    (HeckeWeil.Money.payLt _ _ _ _ _ _ qq90 qq92 qq93) :); have qq135 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq80 qq94) qq134 :);
                                    (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ qq56 qq135) :)
                                  exact Classical.byContradiction qq137))
  unfold cost at c
  refine ⟨I,n,m,f,?_,?_⟩
  · intro i
    rw [Draw.post, div_le_iff₀ m]
    refine (guess I i).trans ?_
    linarith [mul_nonneg (pow_pos hp 20).le ((r.mistakes_budget n).nn I)]
  · apply (r.transfer_error n t).trans
    have e : r.mistakes n I ≤ 4/p.P^20 * r.draw.mass I := by
      rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hp _)]
      linarith [b.nn I]
    apply (add_le_add_left e _).trans
    rw [← mul_assoc (4 * M p), ← mul_assoc (N ι), ← add_mul, mul_left_comm (N ι),
      mul_div_cancel₀ _ (N_pos ι).ne']
    exact mul_le_mul_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                          have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                          let qq3 := 4 / Param.P p ^ 20 + 4 * M p * δ p
                                          let qq4 : ℝ := Nat.cast (Param.r p)
                                          let qq5 := log qq4
                                          have qq6 := HeckeWeil.Money.payLeaf 0 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990592000 qq5
                                          let qq7 := qq4 ^ 100
                                          let qq8 := qq7 ^ 19
                                          let qq9 := log qq8
                                          let qq10 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq9
                                          let qq11 := qq8⁻¹
                                          let qq12 := log qq11
                                          let qq13 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq12
                                          let qq14 := qq10 + qq13
                                          let qq15 := log qq7
                                          let qq16 := HeckeWeil.Money.scale 56713727820156410577229101238628035242666666666666666666666666666666666666666666666666666666666666161256609824560798166631808068509067798118400 qq15
                                          let qq17 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 (log 1) + qq16
                                          have qq18 := HeckeWeil.Money.payRight _ _ _ qq17 _ (HeckeWeil.Money.payLeft _ _ _ qq14 _ qq6)
                                          let qq19 : ℝ := Nat.cast p.t
                                          let qq20 := log (HeckeWeil.Money.NormLemma.qp 1 0) * qq19
                                          let qq21 := HeckeWeil.Money.scale 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990592000 qq20
                                          let qq22 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0)) + qq21
                                          let qq23 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq22
                                          let qq24 := qq7 ^ 20
                                          let qq25 := log qq24
                                          let qq26 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq25
                                          let qq27 := qq24⁻¹
                                          let qq28 := log qq27
                                          let qq29 := qq26 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq28
                                          let qq30 := HeckeWeil.Money.NormLemma.qp 3 0 * qq27
                                          let qq31 := log qq30
                                          let qq32 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq31
                                          let qq33 := qq32 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 (log
                                            (HeckeWeil.Money.NormLemma.qp 3 0))
                                          let qq34 := qq29 + qq33
                                          let qq35 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ qq19)
                                          let qq36 := HeckeWeil.Money.scale 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990592000 qq35
                                          let qq37 := qq36 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                          let qq38 := log qq20
                                          let qq39 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq38
                                          let qq40 := log qq19
                                          let qq41 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 qq40
                                          let qq42 := qq41 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                          let qq43 := qq39 + qq42
                                          let qq44 := qq37 + qq43
                                          let qq45 := qq34 + qq44
                                          have qq46 := HeckeWeil.Money.payLeft _ _ _ qq45 _ (HeckeWeil.Money.payRight _ _ _ qq23 _ qq18)
                                          let qq47 := HeckeWeil.Money.scale 0 qq5
                                          let qq48 := qq47 + qq14
                                          let qq49 := HeckeWeil.Money.scale 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990592000 qq5
                                          let qq50 := qq49 + qq14
                                          let qq51 := qq17 + qq50
                                          let qq52 := qq23 + qq51 + qq45
                                          have qq53 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 100
                                            (qq23 + (qq17 + qq48) + qq45) qq52 qq5 qq46
                                          have qq54 := HeckeWeil.Money.payLeaf 56713727820156410577229101238628035242666666666666666666666666666666666666666666666666666666666666161256609824560798166631808068509067798118400 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq15
                                          have qq55 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 (log 1)) _ qq54
                                          have qq56 := HeckeWeil.Money.payRight _ _ _ qq23 _ (HeckeWeil.Money.payLeft _ _ _ qq48 _ qq55)
                                          have qq57 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq4 100)
                                          have qq58 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq53 (HeckeWeil.Money.payLeft _ _ _ qq45 _ qq56) qq57
                                          let qq59 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920
                                            (log 1) + HeckeWeil.Money.scale 59549414211164231106090556300559437004799999999999999999999999999999999999999999999999999999999999469319440315788838074963398471934521188024320 qq15
                                          have qq60 := HeckeWeil.Money.payRight _ _ _ qq59 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ qq14 qq47 qq9
                                            (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ qq10 qq13 qq9
                                            (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq9)))
                                          have qq61 := HeckeWeil.Money.payLeft _ _ _ qq45 _ (HeckeWeil.Money.payRight _ _ _ qq23 _ qq60)
                                          have qq62 := HeckeWeil.Money.payLeaf 59549414211164231106090556300559437004799999999999999999999999999999999999999999999999999999999999469319440315788838074963398471934521188024320 53878041429148590048367646176696633480533333333333333333333333333333333333333333333333333333333332853193779333332758258300217665083614408212480 qq15
                                          have qq63 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 (log 1)) _ qq62
                                          let qq64 := HeckeWeil.Money.scale 0 qq9
                                          let qq65 := qq47 + (qq64 + qq13)
                                          have qq66 := HeckeWeil.Money.payRight _ _ _ qq23 _ (HeckeWeil.Money.payLeft _ _ _ qq65 _ qq63)
                                          let qq67 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920
                                            (log 1) + HeckeWeil.Money.scale 113427455640312821154458202477256070485333333333333333333333333333333333333333333333333333333333332322513219649121596333263616137018135596236800 qq15
                                          have qq68 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 19
                                            (qq23 + (qq59 + qq65) + qq45) (qq23 + (qq67 + qq65) + qq45) qq15 (HeckeWeil.Money.payLeft _ _ _ qq45 _ qq66)
                                          have qq69 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog qq7 19)
                                          have qq70 := HeckeWeil.Money.stepLL _ _ _ qq58 (HeckeWeil.Money.payLe _ _ _ _ _ _ qq61 qq68 qq69)
                                          have qq71 := HeckeWeil.Money.payRight _ _ _ qq67 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ qq14 qq47 qq9
                                            (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq64 qq10 qq13 qq9
                                            (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq9)))
                                          have qq72 := HeckeWeil.Money.payLeft _ _ _ qq45 _ (HeckeWeil.Money.payRight _ _ _ qq23 _ qq71)
                                          have qq73 := HeckeWeil.Money.payRight _ _ _ qq67 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq14 _ qq47 qq12
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq13 _ qq10 qq12
                                            (@HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq12)))
                                          have qq74 := HeckeWeil.Money.payLeft _ _ _ qq45 _ (HeckeWeil.Money.payRight _ _ _ qq23 _ qq73)
                                          have qq75 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ qq72) qq74 (@HeckeWeil.Money.flipEq qq12 _ (@log_inv qq8))
                                          have qq76 := HeckeWeil.Money.payLeaf 56713727820156410577229101238628035242666666666666666666666666666666666666666666666666666666666666161256609824560798166631808068509067798118400 56713727820156410577229101238628035242666666666666666666666666666666666666666666666666666666666666161256609824560798166631808068509067798118400 qq15
                                          have qq77 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 (log 1)) _ qq76
                                          let qq78 := HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 qq12
                                          let qq79 := qq10 + qq78
                                          let qq80 := qq47 + qq79
                                          have qq81 := HeckeWeil.Money.payRight _ _ _ qq23 _ (HeckeWeil.Money.payLeft _ _ _ qq80 _ qq77)
                                          let qq82 := qq17 + qq80
                                          let qq83 := qq23 + qq82
                                          have qq84 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 20 (qq83 + qq45)
                                            (qq23 + (qq67 + qq80) + qq45) qq15 (HeckeWeil.Money.payLeft _ _ _ qq45 _ qq81)
                                          have qq85 := HeckeWeil.Money.payLeft _ _ _ qq44 _
                                            (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq29 _ qq33 qq25
                                            (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq26 _ _ qq25
                                            (@HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq25)))
                                          have qq86 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog qq7 20)
                                          have qq87 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq84 (HeckeWeil.Money.payRight _ _ _ qq83 _ qq85) qq86
                                          have qq88 := HeckeWeil.Money.stepLL _ _ _ qq70 (HeckeWeil.Money.stepLL _ _ _ qq75 qq87)
                                          have qq89 := HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq28
                                          have qq90 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 qq25) _ qq89
                                          have qq91 := HeckeWeil.Money.payLeft _ _ _ qq44 _ (HeckeWeil.Money.payLeft _ _ _ qq33 _ qq90)
                                          have qq92 := HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq25
                                          let qq93 := HeckeWeil.Money.scale 0 qq28
                                          have qq94 := HeckeWeil.Money.payLeft _ _ _ qq33 _ (HeckeWeil.Money.payLeft _ _ _ qq93 _ qq92)
                                          have qq95 := HeckeWeil.Money.payRight _ _ _ qq83 _ (HeckeWeil.Money.payLeft _ _ _ qq44 _ qq94)
                                          have qq96 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq83 _ qq91) (HeckeWeil.Money.payNeg _ _ _ _ qq95) (@HeckeWeil.Money.weakenEq qq28 _ (@log_inv qq24))
                                          have qq97 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                          have qq98 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq97
                                          have qq99 := HeckeWeil.Money.payLeft _ _ _ qq82 _ (HeckeWeil.Money.payLeft _ _ _ qq22 _ qq98)
                                          let qq100 := qq26 + qq93
                                          let qq101 := qq100 + qq33
                                          let qq102 := qq101 + qq44
                                          let qq103 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq22
                                          let qq104 := qq103 + qq82
                                          let qq105 := qq104 + qq102
                                          have qq106 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq105
                                            (qq83 + qq102) 1 (HeckeWeil.Money.payLeft _ _ _ qq102 _ qq99)
                                          have qq107 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                          have qq108 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ qq107
                                          have qq109 := HeckeWeil.Money.payLeft _ _ _ qq82 _ (HeckeWeil.Money.payLeft _ _ _ qq22 _ qq108)
                                          have qq110 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 qq105
                                            (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq22 + qq82 + qq102)
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ qq102 _ qq109)
                                          have qq111 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq106 qq110 (@HeckeWeil.Money.flipEq _ _
                                            (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                          have qq112 := HeckeWeil.Money.payRight _ _ _ qq37 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq42 _ qq39 _
                                            (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq41 _
                                            (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                          have qq113 := HeckeWeil.Money.payRight _ _ _ qq104 _ (HeckeWeil.Money.payRight _ _ _ qq101 _ qq112)
                                          have qq114 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq102 _ qq109) qq113 (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
                                          have qq115 := HeckeWeil.Money.payRight _ _ _ qq103 _
                                            (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333307473121149354053551149562208746199079452672 _ qq17 qq80 _
                                            (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333307473121149354053551149562208746199079452672 _ _ qq16 _
                                            (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333307473121149354053551149562208746199079452672 _)))
                                          let qq116 := qq39 + (qq41 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                          let qq117 := qq37 + qq116
                                          have qq118 := HeckeWeil.Money.payLeft _ _ _ (qq101 + qq117) _ qq115
                                          have qq119 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq118
                                            (@HeckeWeil.Money.payZero 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333307473121149354053551149562208746199079452672 _)
                                            (HeckeWeil.Money.weakenEq _ _ log_one)
                                          have qq120 := HeckeWeil.Money.payLeft _ _ _ qq117 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ qq33 qq100 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ qq32 _
                                            (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _)))
                                          let qq121 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + qq16 + qq80
                                          let qq122 := qq103 + qq121
                                          have qq123 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                          have qq124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq21 _ qq123)
                                          let qq125 := qq100 + (qq32 + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0)))
                                          let qq126 := qq125 + qq117
                                          have qq127 := HeckeWeil.Money.payLeft _ _ _ qq126 _ (HeckeWeil.Money.payLeft _ _ _ qq121 _ qq124)
                                          let qq128 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666616976366899758425975321617325430327308451840
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq21)
                                          have qq129 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2
                                            (qq122 + qq126) (qq128 + qq121 + qq126) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq127
                                          have qq130 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920
                                            (log 1)
                                          have qq131 := HeckeWeil.Money.payLeft _ _ _ qq80 _ (HeckeWeil.Money.payLeft _ _ _ qq16 _ qq130)
                                          have qq132 := HeckeWeil.Money.payLeft _ _ _ qq126 _ (HeckeWeil.Money.payRight _ _ _ qq128 _ qq131)
                                          have qq133 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq122 _ qq120) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq129 qq132) (@HeckeWeil.Money.weakenEq _ _
                                            (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                          have qq134 := HeckeWeil.Money.stepLL _ _ _ qq114 (HeckeWeil.Money.stepLL _ _ _ qq119 qq133)
                                          have qq135 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq96 qq111) qq134
                                          have qq136 := HeckeWeil.Money.payLeaf 0 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990592000 qq20
                                          have qq137 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666616976366899758425975321617325430327308451840 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq136
                                          have qq138 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq137
                                          let qq139 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308652539833102026265513618598104707700359168 (log 1) + qq16
                                          let qq140 := qq139 + qq80
                                          have qq141 := HeckeWeil.Money.payLeft _ _ _ qq126 _ (HeckeWeil.Money.payLeft _ _ _ qq140 _ qq138)
                                          have qq142 := HeckeWeil.Money.payRight _ _ _ qq125 _
                                            (@HeckeWeil.Money.payLeft 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990592000 qq37 _ qq116 qq35
                                            (@HeckeWeil.Money.payLeft 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990592000 qq36 _ _ qq35
                                            (@HeckeWeil.Money.payLeaf 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990592000 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990592000 qq35)))
                                          let qq143 := HeckeWeil.Money.scale 0 qq20
                                          let qq144 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666616976366899758425975321617325430327308451840
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq143)
                                          let qq145 := qq144 + qq140
                                          have qq146 := HeckeWeil.Money.NormLemma.ticomm qq19 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                          have qq147 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                          have qq148 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ qq146 qq147)
                                          have qq149 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq141 (HeckeWeil.Money.payRight _ _ _ qq145 _ qq142) qq148
                                          have qq150 := HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq31
                                          have qq151 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq150
                                          let qq152 := HeckeWeil.Money.scale 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 qq35
                                          let qq153 := qq152 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                          let qq154 := qq153 + qq116
                                          have qq155 := HeckeWeil.Money.payLeft _ _ _ qq154 _ (HeckeWeil.Money.payRight _ _ _ qq100 _ qq151)
                                          have qq156 := HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 (log
                                            (HeckeWeil.Money.NormLemma.qp 3 0))
                                          let qq157 := HeckeWeil.Money.scale 0 qq31
                                          have qq158 := HeckeWeil.Money.payRight _ _ _ qq100 _ (HeckeWeil.Money.payRight _ _ _ qq157 _ qq156)
                                          have qq159 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payLeft _ _ _ qq154 _ qq158)
                                          let qq160 := qq157 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 (log
                                            (HeckeWeil.Money.NormLemma.qp 3 0))
                                          have qq161 := HeckeWeil.Money.payLeft _ _ _ qq160 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq93 _ qq26 qq28 qq89)
                                          have qq162 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payLeft _ _ _ qq154 _ qq161)
                                          have qq163 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                          have qq164 := HeckeWeil.Money.NormLemma.tr _ _ _ qq163 (HeckeWeil.Money.NormLemma.rpnat qq4 99)
                                          have qq165 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) qq164
                                          have qq166 := HeckeWeil.Money.Translate.r_lt _ (Param.P p) _ _ (HeckeWeil.Money.NormLemma.rr 0) qq165
                                          have qq167 := HeckeWeil.Money.DB.evenPos _ 20 (HeckeWeil.Money.Translate.yes _ _ qq166 hp)
                                          have qq168 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq24) qq167
                                          have qq169 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 3 0 qq27) qq168
                                          have qq170 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq169)
                                          have qq171 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq145 _ qq155) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq159 qq162) qq170
                                          have qq172 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                          let qq173 := HeckeWeil.Money.scale 0 qq40 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                          let qq174 := qq39 + qq173
                                          have qq175 := HeckeWeil.Money.payLeft _ _ _ qq174 _ (HeckeWeil.Money.payRight _ _ _ qq152 _ qq172)
                                          let qq176 := qq29 + qq160
                                          have qq177 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payRight _ _ _ qq176 _ qq175)
                                          have qq178 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 qq40
                                          have qq179 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq178
                                          have qq180 := HeckeWeil.Money.payRight _ _ _ qq153 _ (HeckeWeil.Money.payRight _ _ _ qq39 _ qq179)
                                          have qq181 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payRight _ _ _ qq176 _ qq180)
                                          have qq182 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 qq38
                                          let qq183 := qq152 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                          have qq184 := HeckeWeil.Money.payRight _ _ _ qq183 _ (HeckeWeil.Money.payLeft _ _ _ qq173 _ qq182)
                                          have qq185 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payRight _ _ _ qq176 _ qq184)
                                          have qq194 := fun (qq186 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq187 : HeckeWeil.Money.scale 10000 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have qq189 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                            (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                            (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq186 :); have qq190 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                            (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) qq187 :);
                                            have qq193 := (fun (qq188 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq191 := (HeckeWeil.Money.stepTL _ _ _ qq190 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                            (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) qq188) :); (HeckeWeil.Money.crash _
                                            (HeckeWeil.Money.stepTT _ _ _ qq189 qq191) :) :); (HeckeWeil.Money.refuteLe _ _ qq193 :)
                                          have qq195 := HeckeWeil.Money.protectCut _ qq194 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                          have qq196 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                          have qq197 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                            (@HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                            (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                          have qq198 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) qq197
                                          have qq199 := HeckeWeil.Money.NormLemma.tr _ _ _ qq198 (@HeckeWeil.Money.NormLemma.ti1' _)
                                          have qq200 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) qq199
                                          have qq201 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ qq200) (HeckeWeil.Money.NormLemma.rr qq19)
                                          have qq202 := HeckeWeil.Money.Translate.yes _ _ qq201 (Param.t_big p)
                                          have qq203 := HeckeWeil.Money.DB.mulPP _ _ qq195 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) qq202)
                                          have qq204 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ qq203)
                                          have qq205 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq177 qq181) qq185 qq204
                                          have qq206 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                          have qq207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 qq40) _ qq206
                                          let qq208 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 qq38
                                          have qq209 := HeckeWeil.Money.payRight _ _ _ qq183 _ (HeckeWeil.Money.payRight _ _ _ qq208 _ qq207)
                                          have qq210 := HeckeWeil.Money.payRight _ _ _ qq145 _ (HeckeWeil.Money.payRight _ _ _ qq176 _ qq209)
                                          have qq211 := HeckeWeil.Money.payRight _ _ _ qq176 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq183 qq40
                                            (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq42 qq208 qq40 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ qq41 _ qq40 qq178)))
                                          have qq212 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq210 (HeckeWeil.Money.payRight _ _ _ qq145 _ qq211) (@HeckeWeil.Money.DB.logPosLe _ qq19 (@exp_pos _) qq202)
                                          have qq213 := HeckeWeil.Money.payLeaf 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990592000 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990592000 qq35
                                          have qq214 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq213
                                          let qq215 := qq208 + qq42
                                          have qq216 := HeckeWeil.Money.payRight _ _ _ qq176 _ (HeckeWeil.Money.payLeft _ _ _ qq215 _ qq214)
                                          let qq217 := qq36 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                          let qq218 := qq176 + (qq217 + qq215)
                                          have qq219 := HeckeWeil.Money.payLeft _ _ _ qq218 _
                                            (@HeckeWeil.Money.payRight 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990592000 qq140 _ qq144 qq5
                                            (@HeckeWeil.Money.payRight 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990592000 qq80 _ qq139 qq5
                                            (@HeckeWeil.Money.payLeft 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990592000 qq47 qq49 qq79 qq5 qq6)))
                                          have qq220 := HeckeWeil.Money.DB.rpPos _ qq19 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                          have qq221 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr qq19)
                                          have qq222 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) qq221
                                          have qq223 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) qq222
                                          have qq224 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr qq4) qq223
                                          have qq225 := HeckeWeil.Money.Translate.yes _ _ qq224 (Param.r_eq p)
                                          have qq226 := HeckeWeil.Money.DB.logPosLe _ _ qq220 (HeckeWeil.Money.flipEq _ _ qq225)
                                          have qq227 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq145 _ qq216) qq219 qq226
                                          have qq228 := HeckeWeil.Money.stepLL _ _ _ qq205 (HeckeWeil.Money.stepLL _ _ _ qq212 qq227)
                                          have qq229 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq149 qq171) qq228
                                          have qq230 := HeckeWeil.Money.payLeaf 0 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990590267 qq20
                                          have qq231 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666616976366899758425975321617325430327308451840 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq230
                                          have qq232 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq231
                                          let qq233 := qq139 + (qq49 + qq79)
                                          have qq234 := HeckeWeil.Money.payLeft _ _ _ qq218 _ (HeckeWeil.Money.payLeft _ _ _ qq233 _ qq232)
                                          have qq235 := HeckeWeil.Money.payLt _ _ _ _ _ _
                                            (@HeckeWeil.Money.payZero 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990590267 _) qq234 qq203
                                          let qq236 := HeckeWeil.Money.scale 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990590267 qq20
                                          let qq237 := HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666692459162659628679694621226244374879046467584 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0)) + qq236
                                          let qq238 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq237 + qq233
                                          have qq239 := HeckeWeil.Money.payRight _ _ _ qq238 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq176 qq38
                                            (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq43 qq215 qq217 qq38 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq39 qq208 qq42 qq38 qq182)))
                                          have qq240 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 1
                                          have qq241 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq240
                                          have qq242 := HeckeWeil.Money.payLeft _ _ _ qq233 _ (HeckeWeil.Money.payLeft _ _ _ qq237 _ qq241)
                                          have qq243 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq239 (HeckeWeil.Money.payLeft _ _ _ qq218 _ qq242)
                                          have qq244 := HeckeWeil.Money.payLeaf 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666616976366899758425975321617325430327308451840 75482795759870253719299608918944551738015744
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                          have qq245 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq236 _ qq244)
                                          have qq246 := HeckeWeil.Money.payLeft _ _ _ qq218 _ (HeckeWeil.Money.payLeft _ _ _ qq233 _ qq245)
                                          let qq247 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666616976366899758425975321617325430327308451840
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq236) + qq233 + qq218
                                          have qq248 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 qq247
                                            (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq237 + qq233 + qq218) (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0)) qq246
                                          have qq249 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq243 (HeckeWeil.Money.payNeg _ _ _ _ qq248)
                                          let qq250 := qq217 + qq43
                                          let qq251 := qq176 + qq250
                                          let qq252 := qq38 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                          have qq253 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (qq238 + qq251) qq247 qq252 qq249
                                          have qq254 := HeckeWeil.Money.payLeaf 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330806283049122803990833159040342545338990590267 1733 qq20
                                          have qq255 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666692459162659628679694621226244374879046467584 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq254
                                          have qq256 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq255
                                          have qq257 := HeckeWeil.Money.payLeft _ _ _ qq251 _ (HeckeWeil.Money.payLeft _ _ _ qq233 _ qq256)
                                          have qq258 := HeckeWeil.Money.payLe _ _ _ _ _ _ qq253 qq257 (@HeckeWeil.Money.Bridge.tangent _ qq20 qq38 (@HeckeWeil.Money.Bridge.right qq20) 128 qq203)
                                          have qq259 := HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq12
                                          have qq260 := HeckeWeil.Money.payRight _ _ _ qq49 _ (HeckeWeil.Money.payRight _ _ _ qq10 _ qq259)
                                          let qq261 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666692459162659628679694621226244374879046467584
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq21)
                                          have qq262 := HeckeWeil.Money.payRight _ _ _ qq261 _ (HeckeWeil.Money.payRight _ _ _ qq139 _ qq260)
                                          have qq263 := HeckeWeil.Money.payLeaf 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666692459162659628679694621226244374879046467584 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                          have qq264 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq21 _ qq263)
                                          let qq265 := qq139 + qq50
                                          have qq266 := HeckeWeil.Money.payLeft _ _ _ qq251 _ (HeckeWeil.Money.payLeft _ _ _ qq265 _ qq264)
                                          let qq267 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000000521993150856719602952816647800332436373504
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq21)
                                          let qq268 := qq267 + qq265
                                          have qq269 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 1
                                            (qq261 + qq265 + qq251) (qq268 + qq251) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq266
                                          have qq270 := HeckeWeil.Money.payLeft _ _ _
                                            (HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 (log
                                            (HeckeWeil.Money.NormLemma.qp 3 0))) _ qq150
                                          have qq271 := HeckeWeil.Money.payLeft _ _ _ qq250 _ (HeckeWeil.Money.payRight _ _ _ qq29 _ qq270)
                                          have qq272 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq269 (HeckeWeil.Money.payRight _ _ _ qq268 _ qq271)
                                          have qq273 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame qq7 9) (HeckeWeil.Money.Translate.yes _ _ qq166 hp)
                                          have qq274 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq8) qq273
                                          let qq276 := qq7 ^ 1000
                                          let qq277 := qq276⁻¹
                                          let qq278 := qq277 * qq7 ^ 2
                                          let qq279 := HeckeWeil.Money.NormLemma.qp 3 0 * qq278
                                          let qq280 := qq30 + qq279
                                          let qq283 := HeckeWeil.Money.scale 2 qq279
                                          let qq285 := HeckeWeil.Money.scale 2 qq30
                                          let qq286 := HeckeWeil.Money.scale 0 qq280
                                          let qq287 := qq286 + HeckeWeil.Money.scale 2 qq11
                                          have qq288 := HeckeWeil.Money.payLeft _ _ _ qq287 _ (@HeckeWeil.Money.payLeft 2 qq285 _ qq283 qq30 (@HeckeWeil.Money.payLeaf 2 2 qq30))
                                          let qq289 := HeckeWeil.Money.scale 4 qq30
                                          have qq290 := HeckeWeil.Money.payRight _ _ _ qq289 _ (HeckeWeil.Money.payLeaf 2 2 qq279)
                                          have qq291 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq288 (HeckeWeil.Money.payLeft _ _ _ qq287 _ qq290)
                                          have qq293 := HeckeWeil.Money.payRight _ _ _ qq286 _ (HeckeWeil.Money.payLeaf 0 2 qq11)
                                          let qq294 := qq289 + HeckeWeil.Money.scale 4 qq279
                                          let qq295 := HeckeWeil.Money.scale 0 qq11
                                          have qq296 := HeckeWeil.Money.payLeft _ _ _ qq295 _ (HeckeWeil.Money.payLeaf 0 2 qq280)
                                          let qq298 := qq289 + qq283
                                          let qq299 := HeckeWeil.Money.scale 2 qq280
                                          let qq300 := qq299 + qq295
                                          have qq301 := HeckeWeil.Money.payScale 1 2 (qq298 + qq300) (qq294 + qq300) qq279 (@HeckeWeil.Money.payLeft 2 _ qq294 _ qq279 qq290)
                                          have qq302 := HeckeWeil.Money.payRight _ _ _ qq298 _ (@HeckeWeil.Money.payRight 1 qq295 _ qq299 qq11 (@HeckeWeil.Money.payLeaf 0 1 qq11))
                                          let qq304 := qq299 + HeckeWeil.Money.scale 1 qq11
                                          have qq305 := HeckeWeil.Money.payScale 1 2 (qq285 + qq283 + qq304) (qq298 + qq304) qq30 (@HeckeWeil.Money.payLeft 2 _ qq298 _ qq30 (@HeckeWeil.Money.payLeft 2 qq285 qq289 qq283 qq30
                                            (@HeckeWeil.Money.payLeaf 2 2 qq30)))
                                          have qq309 := fun (qq275 : qq280 = qq280) (qq281 : qq11 < qq280) (qq282 : qq283 < qq11) => have qq292 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ qq280
                                            (@HeckeWeil.Money.payLeft 2 _ _ _ qq280 (@HeckeWeil.Money.payLeaf 0 2 qq280))) qq291 (HeckeWeil.Money.weakenEq _ _ qq275) :); have qq297 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                            (HeckeWeil.Money.payRight _ _ _ qq294 _ qq293) (HeckeWeil.Money.payRight _ _ _ qq294 _ qq296) qq281 :); have qq303 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq301 qq302 qq282 :); have qq308 := (fun
                                            (qq284 : qq285 ≤ qq11) => have qq306 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq305 (@HeckeWeil.Money.payRight 1 qq304 _ _ qq11 (@HeckeWeil.Money.payRight 1 _ _ qq299 qq11
                                            (@HeckeWeil.Money.payLeaf 1 1 qq11))) qq284 :); have qq307 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq292 qq297) (HeckeWeil.Money.stepTL _ _ _ qq303 qq306) :);
                                            (HeckeWeil.Money.crash _ qq307 :) :); (HeckeWeil.Money.refuteLe _ _ qq308 :)
                                          have qq310 := HeckeWeil.Money.Translate.rdiv 4 (Param.P p ^ 20)
                                          let qq311 := Param.X p ^ 100
                                          have qq312 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq311 (Nat.cast (OfNat.ofNat (nat_lit 20)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 20)
                                            (@HeckeWeil.Money.NormLemma.tr _ _ qq24 (@HeckeWeil.Money.NormLemma.co₂ _ _ qq7 _ _ qq165 (@HeckeWeil.Money.NormLemma.qp_nat 19)) (@HeckeWeil.Money.NormLemma.rpnat qq7 19))
                                          have qq313 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq312)
                                          have qq314 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq311 (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 2) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                            (@HeckeWeil.Money.NormLemma.co₂ _ qq311 qq7 _ _ qq165 (HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat qq7 1))
                                          have qq315 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) qq314
                                          have qq316 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 1000)
                                          have qq317 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq311 (Nat.cast (OfNat.ofNat (nat_lit 1000)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 1000)
                                            (@HeckeWeil.Money.NormLemma.tr _ _ qq276 (@HeckeWeil.Money.NormLemma.co₂ _ qq311 qq7 _ _ qq165 (@HeckeWeil.Money.NormLemma.qp_nat 999)) (@HeckeWeil.Money.NormLemma.rpnat qq7 999))
                                          have qq318 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq317)
                                          have qq319 := HeckeWeil.Money.NormLemma.tr _ _ _ qq318 (HeckeWeil.Money.NormLemma.ti1' qq277)
                                          have qq320 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ qq315 (HeckeWeil.Money.NormLemma.tr _ _ _ qq316 qq319)
                                          have qq321 := HeckeWeil.Money.NormLemma.tr _ _ _ qq320 (@HeckeWeil.Money.NormLemma.tr _ _ qq279 (@HeckeWeil.Money.NormLemma.tiass _ _ qq277) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ qq278
                                            (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm _ qq277)))
                                          have qq322 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ qq310 qq313) qq321
                                          have qq323 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 19)
                                          have qq324 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq311 (Nat.cast (OfNat.ofNat (nat_lit 19)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 19)
                                            (@HeckeWeil.Money.NormLemma.tr _ _ qq8 (@HeckeWeil.Money.NormLemma.co₂ _ qq311 qq7 _ _ qq165 (@HeckeWeil.Money.NormLemma.qp_nat 18)) (@HeckeWeil.Money.NormLemma.rpnat qq7 18))
                                          have qq325 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq324)
                                          have qq326 := HeckeWeil.Money.NormLemma.tr _ _ _ qq325 (HeckeWeil.Money.NormLemma.ti1' qq11)
                                          have qq327 := HeckeWeil.Money.Translate.r_le qq3 _ _ _ qq322 (HeckeWeil.Money.NormLemma.tr _ _ _ qq323 qq326)
                                          let qq330 := log qq279
                                          let qq331 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq330
                                          have qq336 := fun (qq329 : qq331 < qq12) (qq332 : 0 < qq11) => have qq335 := (fun (qq333 : qq11 ≤ qq283) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ qq11 qq12
                                            (HeckeWeil.Money.Bridge.right qq11) _ qq283 qq331 (@HeckeWeil.Money.Bridge.dyadic _ qq279 qq330 (@HeckeWeil.Money.Bridge.right qq279) 1) qq332 qq333) qq329 :);
                                            (HeckeWeil.Money.refuteLe _ _ qq335 :)
                                          let qq338 := HeckeWeil.Money.scale 100 qq5
                                          let qq339 := HeckeWeil.Money.scale 19 qq15
                                          let qq340 := -qq9
                                          let qq341 := log qq276
                                          let qq342 := log qq277
                                          let qq343 := log (qq7 ^ 2)
                                          let qq344 := log qq278
                                          let qq345 := qq342 + qq343
                                          let qq346 := log (HeckeWeil.Money.NormLemma.qp 3 0) + qq344
                                          have qq369 := HeckeWeil.Money.payLeaf 0 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789568000 qq5
                                          let qq370 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920000 qq15
                                          let qq371 := qq13 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 (log
                                            (HeckeWeil.Money.NormLemma.qp 3 0))
                                          let qq372 := qq10 + qq371
                                          have qq373 := HeckeWeil.Money.payLeft _ _ _ qq372 _ (HeckeWeil.Money.payRight _ _ _ qq370 _ qq369)
                                          let qq374 := HeckeWeil.Money.scale 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789568000 qq20
                                          let qq375 := qq374 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 (log 1)
                                          let qq376 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0)) + qq375
                                          let qq377 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq376
                                          let qq378 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq341
                                          let qq379 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq342
                                          let qq380 := qq378 + qq379
                                          let qq381 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq343
                                          let qq382 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq344
                                          let qq383 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq330
                                          let qq384 := qq382 + qq383
                                          let qq385 := qq381 + qq384
                                          let qq386 := qq380 + qq385
                                          let qq387 := HeckeWeil.Money.scale 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789568000 qq35
                                          let qq388 := qq387 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                          let qq389 := qq388 + qq43
                                          let qq390 := qq386 + qq389
                                          have qq391 := HeckeWeil.Money.payLeft _ _ _ qq390 _ (HeckeWeil.Money.payRight _ _ _ qq377 _ qq373)
                                          let qq392 := qq370 + qq47
                                          let qq393 := qq370 + HeckeWeil.Money.scale 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789568000 qq5
                                          let qq394 := qq393 + qq372
                                          let qq395 := qq377 + qq394
                                          have qq396 := HeckeWeil.Money.payScale 2776136976796656297755364505630842325128533333333333333333333333333333333333333333333333333333333308593511050912251070256627004953518868717895680 100
                                            (qq377 + (qq392 + qq372) + qq390) (qq395 + qq390) qq5 qq391
                                          have qq397 := HeckeWeil.Money.payRight _ _ _ qq377 _
                                            (@HeckeWeil.Money.payLeft 2776136976796656297755364505630842325128533333333333333333333333333333333333333333333333333333333308593511050912251070256627004953518868717895680 qq392 _ qq372 qq15
                                            (@HeckeWeil.Money.payLeft 2776136976796656297755364505630842325128533333333333333333333333333333333333333333333333333333333308593511050912251070256627004953518868717895680 qq370 _ qq47 qq15
                                            (@HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920000 2776136976796656297755364505630842325128533333333333333333333333333333333333333333333333333333333308593511050912251070256627004953518868717895680 qq15)))
                                          have qq399 := HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq9
                                          let qq400 := HeckeWeil.Money.scale 5611823367804476826616819567562244087261866666666666666666666666666666666666666666666666666666666616656341542140290978588217408378972258623815680 qq15 + qq47
                                          have qq401 := HeckeWeil.Money.payRight _ _ _ qq400 _ (HeckeWeil.Money.payLeft _ _ _ qq371 _ qq399)
                                          have qq402 := HeckeWeil.Money.payLeft _ _ _ qq390 _ (HeckeWeil.Money.payRight _ _ _ qq377 _ qq401)
                                          let qq403 := qq64 + qq371
                                          have qq404 := HeckeWeil.Money.payLeft _ _ _ qq403 _
                                            (@HeckeWeil.Money.payLeft 53878041429148590048367646176696633480533333333333333333333333333333333333333333333333333333333332853193779333332758258300217665083614408212480 _ _ qq47 qq15
                                            (@HeckeWeil.Money.payLeaf 5611823367804476826616819567562244087261866666666666666666666666666666666666666666666666666666666616656341542140290978588217408378972258623815680 53878041429148590048367646176696633480533333333333333333333333333333333333333333333333333333333332853193779333332758258300217665083614408212480 qq15))
                                          have qq405 := HeckeWeil.Money.payLeft _ _ _ qq390 _ (HeckeWeil.Money.payRight _ _ _ qq377 _ qq404)
                                          let qq406 := HeckeWeil.Money.scale 5665701409233625416665187213738940720742399999999999999999999999999999999999999999999999999999999949509535321473623736846517626044055873032028160 qq15 + qq47
                                          have qq407 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 19
                                            (qq377 + (qq400 + qq403) + qq390) (qq377 + (qq406 + qq403) + qq390) qq15 qq405
                                          have qq409 := HeckeWeil.Money.payNeg _ _ _ _
                                            (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ qq390 qq9
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ qq377 qq9
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq403 qq372 qq406 qq9
                                            (HeckeWeil.Money.payLeft _ _ _ qq371 _ qq399))))
                                          have qq410 := HeckeWeil.Money.payRight _ _ _ qq377 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq372 _ qq406 qq12
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq371 _ qq10 qq12
                                            (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq13 qq78 _ qq12 qq259)))
                                          let qq412 := qq10 + (qq78 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 (log
                                            (HeckeWeil.Money.NormLemma.qp 3 0)))
                                          have qq413 := HeckeWeil.Money.payLeft _ _ _ qq412 _
                                            (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920000 _ _ qq47 qq15
                                            (@HeckeWeil.Money.payLeaf 2830015018225804887803732151807538958609066666666666666666666666666666666666666666666666666666666641446704830245583828514927222618602483126108160 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920000 qq15))
                                          have qq414 := HeckeWeil.Money.payLeft _ _ _ qq390 _ (HeckeWeil.Money.payRight _ _ _ qq377 _ qq413)
                                          let qq415 := qq377 + (HeckeWeil.Money.scale 2830015018225804887803732151807538958609066666666666666666666666666666666666666666666666666666666641446704830245583828514927222618602483126108160 qq15 + qq47 + qq412)
                                          have qq416 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 1000
                                            (qq415 + qq390) (qq377 + (qq406 + qq412) + qq390) qq15 qq414
                                          have qq417 := HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq341
                                          have qq418 := HeckeWeil.Money.payLeft _ _ _ qq385 _ (HeckeWeil.Money.payLeft _ _ _ qq379 _ qq417)
                                          have qq419 := HeckeWeil.Money.payRight _ _ _ qq415 _ (HeckeWeil.Money.payLeft _ _ _ qq389 _ qq418)
                                          have qq421 := HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq342
                                          have qq422 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 qq341) _ qq421
                                          have qq423 := HeckeWeil.Money.payLeft _ _ _ qq389 _ (HeckeWeil.Money.payLeft _ _ _ qq385 _ qq422)
                                          let qq424 := HeckeWeil.Money.scale 0 qq342
                                          have qq425 := HeckeWeil.Money.payLeft _ _ _ qq385 _ (HeckeWeil.Money.payLeft _ _ _ qq424 _ qq417)
                                          have qq426 := HeckeWeil.Money.payRight _ _ _ qq415 _ (HeckeWeil.Money.payLeft _ _ _ qq389 _ qq425)
                                          let qq430 := qq378 + qq424
                                          have qq431 := HeckeWeil.Money.payRight _ _ _ qq430 _
                                            (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ qq381 qq384 qq343
                                            (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq343))
                                          have qq432 := HeckeWeil.Money.payRight _ _ _ qq415 _ (HeckeWeil.Money.payLeft _ _ _ qq389 _ qq431)
                                          have qq433 := HeckeWeil.Money.payRight _ _ _ qq377 _
                                            (@HeckeWeil.Money.payLeft 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 _ qq392 qq412 qq15
                                            (@HeckeWeil.Money.payLeft 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 _ qq370 qq47 qq15
                                            (@HeckeWeil.Money.payLeaf 2830015018225804887803732151807538958609066666666666666666666666666666666666666666666666666666666641446704830245583828514927222618602483126108160 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 qq15)))
                                          let qq434 := HeckeWeil.Money.scale 0 qq343
                                          let qq435 := qq430 + (qq434 + qq384)
                                          let qq436 := qq435 + qq389
                                          let qq437 := qq392 + qq412
                                          let qq438 := qq377 + qq437 + qq436
                                          have qq439 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2
                                            (qq415 + qq436) qq438 qq15 (HeckeWeil.Money.payLeft _ _ _ qq436 _ qq433)
                                          let qq441 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq376 + qq437
                                          let qq442 := qq441 + qq436
                                          have qq443 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq442 qq438 1
                                            (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq436 _
                                            (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ qq377 qq437 _
                                            (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ qq376 _ qq98)))
                                          have qq444 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 qq442
                                            (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq376 + qq437 + qq436)
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                            (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq441 _ qq436 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq437 _
                                            (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq376 _ qq108)))
                                          have qq446 := HeckeWeil.Money.payRight _ _ _ qq435 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq43 qq116 qq388 _
                                            (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq42 _ qq39 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq41 _ qq206)))
                                          have qq448 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333307473121149354053551149562208746199079452672
                                            (log 1)
                                          have qq449 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ qq374 _ qq448)
                                          have qq450 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq449
                                          let qq451 := qq435 + (qq388 + qq116)
                                          have qq452 := HeckeWeil.Money.payLeft _ _ _ qq451 _ (HeckeWeil.Money.payLeft _ _ _ qq437 _ qq450)
                                          let qq454 := qq374 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)
                                          let qq455 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq454)
                                          have qq456 := HeckeWeil.Money.payRight _ _ _ qq455 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ qq412 qq392 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ qq10 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ qq78 _ qq156)))
                                          have qq457 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
                                            (@HeckeWeil.Money.payLeft 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 _ _ qq454 _ qq123)
                                          let qq458 := qq392 + (qq10 + (qq78 + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                          have qq459 := HeckeWeil.Money.payLeft _ _ _ qq451 _ (HeckeWeil.Money.payLeft _ _ _ qq458 _ qq457)
                                          have qq460 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2
                                            (qq455 + qq458 + qq451) (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666616976366899758425975321617325430327308451840
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq454) + qq458 + qq451) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq459
                                          have qq461 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666616976366899758425975321617325430327308451840 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ qq374 _ qq130)
                                          have qq462 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq461
                                          have qq463 := HeckeWeil.Money.payLeft _ _ _ qq451 _ (HeckeWeil.Money.payLeft _ _ _ qq458 _ qq462)
                                          have qq467 := HeckeWeil.Money.payLeaf 0 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789568000 qq20
                                          have qq468 := HeckeWeil.Money.payLeft _ _ _
                                            (HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308652539833102026265513618598104707700359168 (log 1)) _ qq467
                                          have qq469 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666616976366899758425975321617325430327308451840 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq468
                                          have qq470 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq469
                                          have qq471 := HeckeWeil.Money.payLeft _ _ _ qq451 _ (HeckeWeil.Money.payLeft _ _ _ qq458 _ qq470)
                                          have qq472 := HeckeWeil.Money.payRight _ _ _ qq435 _
                                            (@HeckeWeil.Money.payLeft 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789568000 qq388 _ qq116 qq35
                                            (@HeckeWeil.Money.payLeft 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789568000 qq387 _ _ qq35
                                            (@HeckeWeil.Money.payLeaf 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789568000 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789568000 qq35)))
                                          let qq473 := qq143 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308652539833102026265513618598104707700359168 (log 1)
                                          let qq474 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666616976366899758425975321617325430327308451840
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq473)
                                          let qq475 := qq474 + qq458
                                          have qq477 := HeckeWeil.Money.payRight _ _ _ qq430 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ qq384 qq434 qq344
                                            (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ qq382 qq383 qq344
                                            (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq344)))
                                          let qq478 := HeckeWeil.Money.scale 555227395359331259551072901126168465025706666666666666666666666666666666666666666666666666666666661718702210182450214051325400990703773743579136000 qq35
                                          let qq479 := qq478 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                          let qq480 := qq479 + qq116
                                          have qq481 := HeckeWeil.Money.payRight _ _ _ qq475 _ (HeckeWeil.Money.payLeft _ _ _ qq480 _ qq477)
                                          let qq482 := HeckeWeil.Money.scale 0 qq344
                                          let qq483 := qq482 + qq383
                                          let qq484 := qq434 + qq483
                                          have qq485 := HeckeWeil.Money.payLeft _ _ _ qq484 _ (HeckeWeil.Money.payRight _ _ _ qq378 _ qq421)
                                          have qq486 := HeckeWeil.Money.payRight _ _ _ qq475 _ (HeckeWeil.Money.payLeft _ _ _ qq480 _ qq485)
                                          have qq487 := HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq343
                                          have qq488 := HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq484
                                            (qq381 + qq483) qq380 qq343 (HeckeWeil.Money.payLeft _ _ _ qq483 _ qq487)
                                          have qq489 := HeckeWeil.Money.payRight _ _ _ qq475 _ (HeckeWeil.Money.payLeft _ _ _ qq480 _ qq488)
                                          have qq491 := HeckeWeil.Money.payRight _ _ _ qq380 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ qq483 qq381 qq330
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ qq383 qq482 qq330
                                            (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq330)))
                                          have qq492 := HeckeWeil.Money.payRight _ _ _ qq475 _ (HeckeWeil.Money.payLeft _ _ _ qq480 _ qq491)
                                          have qq493 := HeckeWeil.Money.payRight _ _ _ qq474 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ qq412 qq392 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ qq10 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ qq78 _ qq156)))
                                          let qq494 := HeckeWeil.Money.scale 0 qq330
                                          have qq495 := HeckeWeil.Money.payLeft _ _ _ (qq380 + (qq381 + (qq482 + qq494)) + qq480) _ qq493
                                          have qq496 := HeckeWeil.Money.payRight _ _ _ qq380 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ qq381 qq344
                                            (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq482 qq382 qq494 qq344
                                            (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq344)))
                                          let qq497 := qq474 + qq437
                                          have qq498 := HeckeWeil.Money.payRight _ _ _ qq497 _ (HeckeWeil.Money.payLeft _ _ _ qq480 _ qq496)
                                          have qq500 := HeckeWeil.Money.payLeft _ _ _ qq174 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq478 _ qq172)
                                          let qq501 := qq380 + (qq381 + (qq382 + qq494))
                                          have qq502 := HeckeWeil.Money.payRight _ _ _ qq497 _ (HeckeWeil.Money.payRight _ _ _ qq501 _ qq500)
                                          have qq503 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq502 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq497 qq40
                                            (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq480 qq501 qq40 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq174 qq116 qq479 qq40
                                            (HeckeWeil.Money.payRight _ _ _ qq39 _ qq179))))
                                          have qq505 := HeckeWeil.Money.payLeaf 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                          have qq506 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq473 _ qq505)
                                          let qq507 := qq478 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                          let qq508 := qq501 + (qq507 + (qq208 + qq173))
                                          have qq509 := HeckeWeil.Money.payLeft _ _ _ qq508 _ (HeckeWeil.Money.payLeft _ _ _ qq437 _ qq506)
                                          let qq510 := HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0)) + qq473
                                          let qq511 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq510 + qq437 + qq508
                                          have qq512 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 qq511
                                            (qq497 + qq508) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq509
                                          have qq513 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
                                          have qq514 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq513
                                          have qq515 := HeckeWeil.Money.payLeft _ _ _ qq437 _ (HeckeWeil.Money.payLeft _ _ _ qq510 _ qq514)
                                          let qq516 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq510
                                          let qq517 := qq516 + qq437
                                          have qq518 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 qq511
                                            (qq517 + qq508) 1 (HeckeWeil.Money.payLeft _ _ _ qq508 _ qq515)
                                          have qq522 := HeckeWeil.Money.payRight _ _ _ qq501 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq215 qq507 qq40
                                            (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq42 qq208 qq40 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ qq41 _ qq40 qq178)))
                                          have qq524 := HeckeWeil.Money.payRight _ _ _ qq501 _
                                            (@HeckeWeil.Money.payLeft 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789568000 _ qq507 qq215 qq35
                                            (@HeckeWeil.Money.payLeft 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789568000 qq387 qq478 _ qq35
                                            (@HeckeWeil.Money.payLeaf 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789568000 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789568000 qq35)))
                                          have qq526 := HeckeWeil.Money.payLeaf 0 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789566267 qq20
                                          have qq527 := HeckeWeil.Money.payLeft _ _ _
                                            (HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308652539833102026265513618598104707700359168 (log 1)) _ qq526
                                          have qq528 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq527
                                          have qq529 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq528
                                          have qq530 := HeckeWeil.Money.payLeft _ _ _ (qq393 + qq412) _ qq529
                                          let qq531 := qq387 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                          let qq532 := qq531 + qq215
                                          let qq533 := qq501 + qq532
                                          have qq536 := HeckeWeil.Money.payRight _ _ _ qq393 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq371 _ qq10 qq12
                                            (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq13 qq78 _ qq12 qq259))
                                          let qq537 := HeckeWeil.Money.scale 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789566267 qq20 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308652539833102026265513618598104707700359168
                                            (log 1)
                                          let qq538 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq537)
                                          have qq539 := HeckeWeil.Money.payLeft _ _ _ qq533 _ (HeckeWeil.Money.payRight _ _ _ qq538 _ qq536)
                                          have qq540 := HeckeWeil.Money.payLeaf 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                          have qq541 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq537 _ qq540)
                                          have qq542 := HeckeWeil.Money.payLeft _ _ _ qq533 _ (HeckeWeil.Money.payLeft _ _ _ qq394 _ qq541)
                                          let qq543 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq537) + qq394
                                          have qq544 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 1
                                            (qq538 + qq394 + qq533) (qq543 + qq533) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq542
                                          have qq545 := HeckeWeil.Money.payRight _ _ _ qq380 _
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ qq384 qq381 qq330
                                            (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq494 qq383 qq382 qq330
                                            (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 qq330)))
                                          have qq546 := HeckeWeil.Money.payRight _ _ _ qq543 _ (HeckeWeil.Money.payLeft _ _ _ qq532 _ qq545)
                                          let qq548 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0)) + qq537
                                          let qq549 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq548 + qq394
                                          have qq550 := HeckeWeil.Money.payRight _ _ _ qq549 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq532 qq386 qq38
                                            (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq43 qq215 qq531 qq38 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq39 qq208 qq42 qq38 qq182)))
                                          have qq551 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
                                          have qq552 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq551
                                          have qq553 := HeckeWeil.Money.payLeft _ _ _ qq394 _ (HeckeWeil.Money.payLeft _ _ _ qq548 _ qq552)
                                          let qq554 := qq386 + qq532
                                          have qq555 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq550 (HeckeWeil.Money.payLeft _ _ _ qq554 _ qq553)
                                          have qq556 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 75482795759870253719299608918944551738015744
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                          have qq557 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq537 _ qq556)
                                          have qq558 := HeckeWeil.Money.payLeft _ _ _ qq554 _ (HeckeWeil.Money.payLeft _ _ _ qq394 _ qq557)
                                          let qq559 := qq543 + qq554
                                          have qq560 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 qq559
                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq548 + qq394 + qq554) (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0)) qq558
                                          have qq561 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq555 (HeckeWeil.Money.payNeg _ _ _ _ qq560)
                                          let qq562 := qq386 + (qq531 + qq43)
                                          have qq563 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (qq549 + qq562) qq559 qq252 qq561
                                          have qq564 := HeckeWeil.Money.payLeaf 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789566267 1733 qq20
                                          have qq565 := HeckeWeil.Money.payLeft _ _ _
                                            (HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308652539833102026265513618598104707700359168 (log 1)) _ qq564
                                          have qq566 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ qq565
                                          have qq567 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq566
                                          have qq568 := HeckeWeil.Money.payLeft _ _ _ qq562 _ (HeckeWeil.Money.payLeft _ _ _ qq394 _ qq567)
                                          have qq570 := HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 589709341873986357182028194679254310453248
                                            (log 1)
                                          have qq571 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ qq374 _ qq570)
                                          have qq572 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq571
                                          have qq573 := HeckeWeil.Money.payLeft _ _ _ qq562 _ (HeckeWeil.Money.payLeft _ _ _ qq394 _ qq572)
                                          have qq574 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                          have qq575 := HeckeWeil.Money.payRight _ _ _
                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq375 _ qq574)
                                          have qq576 := HeckeWeil.Money.payLeft _ _ _ qq562 _ (HeckeWeil.Money.payLeft _ _ _ qq394 _ qq575)
                                          have qq577 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2
                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq375) + qq394 + qq562) (qq395 + qq562) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq576
                                          have qq578 := HeckeWeil.Money.payRight _ _ _ qq395 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq389 qq386 _
                                            (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq531 qq388 qq43 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq387 _ qq172)))
                                          have qq579 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                          have qq587 := fun (qq337 : qq15 = qq338 → qq9 = qq339 → qq12 = qq340 → qq341 = HeckeWeil.Money.scale 1000 qq15 → qq342 = -qq341 → qq343 = HeckeWeil.Money.scale 2 qq15 → log 1 = 0 → log
                                            (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 → qq35 = qq20 → qq344 = qq345 → qq330 = qq346 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0)) → qq35 ≤ qq5 → 0 < qq20 → qq12 ≤ qq331 → 1 ≤ HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                            (qq347 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 qq252 ≤ qq20) (qq348 : qq38 = log (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq40) (qq349 : 0 < qq20) (qq350 : qq330 = qq346)
                                            (qq351 : qq344 = qq345) (qq352 : qq35 ≤ qq5) (qq353 : qq35 = qq20) (qq354 : log (rexp
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ qq40) (qq355 : log
                                            (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (qq356 : HeckeWeil.Money.scale 10000 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (qq357 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                            (qq358 : log 1 = 0) (qq359 : log (rexp
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                            (qq360 : HeckeWeil.Money.scale 1
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                            (qq361 : qq343 = HeckeWeil.Money.scale 2 qq15) (qq362 : qq342 = -qq341) (qq363 : qq341 = HeckeWeil.Money.scale 1000 qq15) (qq364 : qq12 = qq340) (qq365 : qq9 = qq339) (qq366 : qq15 = qq338)
                                            (qq367 : @LT.lt ℝ _ 0 1) => have qq398 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq396 (HeckeWeil.Money.payLeft _ _ _ qq390 _ qq397) (HeckeWeil.Money.flipEq _ _ qq366) :);
                                            have qq408 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq402 qq407 (HeckeWeil.Money.weakenEq _ _ qq365) :); have qq411 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq409
                                            (HeckeWeil.Money.payLeft _ _ _ qq390 _ qq410) (HeckeWeil.Money.flipEq _ _ qq364) :); have qq420 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq416 qq419 (HeckeWeil.Money.flipEq _ _ qq363) :);
                                            have qq427 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq415 _ qq423) (HeckeWeil.Money.payNeg _ _ _ _ qq426) (@HeckeWeil.Money.weakenEq qq342 _ qq362) :);
                                            have qq428 := (HeckeWeil.Money.stepLL _ _ _ qq411 (HeckeWeil.Money.stepLL _ _ _ qq420 qq427) :); have qq429 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq398 qq408) qq428 :);
                                            have qq440 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq432 qq439 (HeckeWeil.Money.weakenEq _ _ qq361) :); have qq445 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq443 qq444
                                            (@HeckeWeil.Money.flipEq _ _ qq360) :); have qq447 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 qq441 _ qq436 _
                                            (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq437 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq376 _ qq108)))
                                            (HeckeWeil.Money.payRight _ _ _ qq441 _ qq446) (@HeckeWeil.Money.flipEq _ _ qq359) :); have qq453 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq452
                                            (@HeckeWeil.Money.payZero 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333307473121149354053551149562208746199079452672 _)
                                            (HeckeWeil.Money.weakenEq _ _ qq358) :); have qq464 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq451 _ qq456) (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq460 qq463)
                                            (@HeckeWeil.Money.weakenEq _ _ qq355) :); have qq465 := (HeckeWeil.Money.stepLL _ _ _ qq447 (HeckeWeil.Money.stepLL _ _ _ qq453 qq464) :); have qq466 := (HeckeWeil.Money.stepLL _ _ _
                                            (HeckeWeil.Money.stepLL _ _ _ qq440 qq445) qq465 :); have qq476 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq471 (HeckeWeil.Money.payRight _ _ _ qq475 _ qq472) (HeckeWeil.Money.flipEq _ _ qq353) :);
                                            have qq490 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq481 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq486 qq489) (HeckeWeil.Money.weakenEq _ _ qq351) :);
                                            have qq499 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq492 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq495 qq498) (HeckeWeil.Money.weakenEq _ _ qq350) :);
                                            have qq504 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq503 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq497 qq38
                                            (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq501 qq38 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 qq174 _ _ qq38
                                            (HeckeWeil.Money.payLeft _ _ _ qq173 _ qq182)))) (@HeckeWeil.Money.flipEq qq38 _ qq348) :); have qq519 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq512 qq518 qq356 :);
                                            have qq520 := (HeckeWeil.Money.stepLT _ _ _ qq499 (HeckeWeil.Money.stepLT _ _ _ qq504 qq519) :); have qq521 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq476 qq490) qq520 :);
                                            have qq523 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ qq508 qq517 _
                                            (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq501 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq507 _
                                            (HeckeWeil.Money.payRight _ _ _ qq208 _ qq207)))) (HeckeWeil.Money.payRight _ _ _ qq517 _ qq522) qq354 :); have qq525 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                            (HeckeWeil.Money.payRight _ _ _ qq517 _ qq524)
                                            (@HeckeWeil.Money.payLeft 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789568000 qq517 _ _ qq5
                                            (@HeckeWeil.Money.payRight 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789568000 qq437 _ qq516 qq5
                                            (@HeckeWeil.Money.payLeft 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789568000 qq392 qq393 qq412 qq5
                                            (HeckeWeil.Money.payRight _ _ _ qq370 _ qq369)))) qq352 :); have qq534 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                            (@HeckeWeil.Money.payZero 277613697679665629775536450563084232512853333333333333333333333333333333333333333333333333333333330859351105091225107025662700495351886871789566267 _)
                                            (HeckeWeil.Money.payLeft _ _ _ qq533 _ qq530) qq349 :); have qq535 := (HeckeWeil.Money.stepLT _ _ _ qq523 (HeckeWeil.Money.stepLT _ _ _ qq525 qq534) :);
                                            have qq569 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq563 qq568 qq347 :); have qq586 := (fun (qq368 : qq12 ≤ qq331) => have qq547 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq539
                                            (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq544 qq546) qq368 :); have qq580 := (qq337 qq366 qq365 qq364 qq363 qq362 qq361 qq358 qq355 qq353 qq351 qq350 qq357 qq352 qq349 qq368 :);
                                            have qq581 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                            (HeckeWeil.Money.Bridge.dyadic _ _ _ qq579 2) qq367 qq580 :); have qq582 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq573 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq577 qq578) qq581 :);
                                            have qq583 := (HeckeWeil.Money.stepLL _ _ _ qq547 (HeckeWeil.Money.stepLL _ _ _ qq569 qq582) :); have qq584 := (HeckeWeil.Money.stepTT _ _ _ qq521 (HeckeWeil.Money.stepTL _ _ _ qq535 qq583) :);
                                            have qq585 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq429 qq466) qq584 :); (HeckeWeil.Money.crash _ qq585 :) :); (HeckeWeil.Money.refuteLe _ _ qq586 :)
                                          let qq604 := HeckeWeil.Money.scale 5908 qq9
                                          have qq605 := HeckeWeil.Money.payLeft _ _ _ qq604 _ (HeckeWeil.Money.payLeaf 0 578393200 qq5)
                                          let qq606 := HeckeWeil.Money.scale 5908 (log 1) + HeckeWeil.Money.scale 5908000 qq15
                                          let qq607 := HeckeWeil.Money.scale 578393200 qq20
                                          let qq608 := HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq607
                                          let qq609 := HeckeWeil.Money.scale 6931 1 + qq608
                                          have qq610 := HeckeWeil.Money.payRight _ _ _ qq609 _ (HeckeWeil.Money.payRight _ _ _ qq606 _ qq605)
                                          let qq611 := HeckeWeil.Money.scale 5908 qq12
                                          let qq612 := HeckeWeil.Money.scale 5908 qq341
                                          let qq613 := qq612 + HeckeWeil.Money.scale 5908 qq342
                                          let qq614 := qq611 + HeckeWeil.Money.scale 5908 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + qq613
                                          let qq615 := HeckeWeil.Money.scale 5908 qq343
                                          let qq616 := HeckeWeil.Money.scale 5908 qq344
                                          let qq617 := qq615 + qq616
                                          let qq618 := HeckeWeil.Money.scale 5908 qq330
                                          let qq619 := HeckeWeil.Money.scale 578393200 qq35
                                          let qq620 := qq618 + qq619
                                          let qq621 := qq617 + qq620
                                          let qq622 := qq614 + qq621
                                          let qq623 := qq47 + qq604
                                          let qq624 := qq606 + qq623
                                          let qq625 := qq609 + qq624
                                          let qq626 := qq606 + (HeckeWeil.Money.scale 578393200 qq5 + qq604)
                                          have qq627 := HeckeWeil.Money.payScale 5783932 100 (qq625 + qq622) (qq609 + qq626 + qq622) qq5 (HeckeWeil.Money.payLeft _ _ _ qq622 _ qq610)
                                          have qq628 := HeckeWeil.Money.payRight _ _ _ qq609 _ (@HeckeWeil.Money.payLeft 5783932 qq606 _ qq623 qq15 (@HeckeWeil.Money.payRight 5783932 _ _ _ qq15
                                            (@HeckeWeil.Money.payLeaf 5908000 5783932 qq15)))
                                          have qq630 := HeckeWeil.Money.payRight _ _ _ qq47 _ (HeckeWeil.Money.payLeaf 0 5908 qq9)
                                          let qq631 := HeckeWeil.Money.scale 5908 (log 1) + HeckeWeil.Money.scale 11691932 qq15
                                          have qq632 := HeckeWeil.Money.payRight _ _ _ qq609 _ (HeckeWeil.Money.payRight _ _ _ qq631 _ qq630)
                                          have qq633 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5908 (log 1)) _ (HeckeWeil.Money.payLeaf 11691932 112252 qq15)
                                          let qq634 := qq47 + qq64
                                          have qq635 := HeckeWeil.Money.payRight _ _ _ qq609 _ (HeckeWeil.Money.payLeft _ _ _ qq634 _ qq633)
                                          let qq636 := HeckeWeil.Money.scale 5908 (log 1) + HeckeWeil.Money.scale 11804184 qq15
                                          have qq637 := HeckeWeil.Money.payScale 5908 19 (qq609 + (qq631 + qq634) + qq622) (qq609 + (qq636 + qq634) + qq622) qq15 (HeckeWeil.Money.payLeft _ _ _ qq622 _ qq635)
                                          have qq639 := HeckeWeil.Money.payNeg _ _ _ _ (@HeckeWeil.Money.payLeft 5908 _ _ qq622 qq9 (@HeckeWeil.Money.payRight 5908 _ _ qq609 qq9 (@HeckeWeil.Money.payRight 5908 qq634 qq623 qq636 qq9 qq630)))
                                          have qq640 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5908 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payLeaf 5908 5908 qq12)
                                          have qq641 := HeckeWeil.Money.payLeft _ _ _ qq621 _ (HeckeWeil.Money.payLeft _ _ _ qq613 _ qq640)
                                          let qq642 := qq609 + (qq636 + qq623)
                                          have qq644 := HeckeWeil.Money.payRight _ _ _ qq609 _ (@HeckeWeil.Money.payLeft 5908000 _ qq636 qq623 qq15 (@HeckeWeil.Money.payRight 5908000 _ _ _ qq15
                                            (@HeckeWeil.Money.payLeaf 5896184 5908000 qq15)))
                                          let qq645 := HeckeWeil.Money.scale 11816 qq12
                                          let qq646 := qq645 + HeckeWeil.Money.scale 5908 (log (HeckeWeil.Money.NormLemma.qp 3 0))
                                          let qq647 := qq646 + qq613
                                          let qq648 := qq647 + qq621
                                          let qq649 := qq609 + (HeckeWeil.Money.scale 5908 (log 1) + HeckeWeil.Money.scale 5896184 qq15 + qq623)
                                          have qq650 := HeckeWeil.Money.payScale 5908 1000 (qq649 + qq648) (qq642 + qq648) qq15 (HeckeWeil.Money.payLeft _ _ _ qq648 _ qq644)
                                          have qq651 := HeckeWeil.Money.payLeft _ _ _ qq621 _ (@HeckeWeil.Money.payRight 5908 qq613 _ qq646 qq341 (@HeckeWeil.Money.payLeft 5908 qq612 _ _ qq341 (@HeckeWeil.Money.payLeaf 5908 5908 qq341)))
                                          have qq654 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 11816 qq341) _ (HeckeWeil.Money.payLeaf 0 5908 qq342)
                                          have qq655 := HeckeWeil.Money.payLeft _ _ _ qq621 _ (HeckeWeil.Money.payRight _ _ _ qq646 _ qq654)
                                          have qq656 := HeckeWeil.Money.payLeft _ _ _ qq621 _ (@HeckeWeil.Money.payRight 5908 _ _ qq646 qq341 (@HeckeWeil.Money.payLeft 5908 qq612 _ qq424 qq341 (@HeckeWeil.Money.payLeaf 5908 5908 qq341)))
                                          have qq657 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq649 _ qq656)
                                          let qq659 := qq612 + qq424
                                          let qq660 := qq646 + qq659
                                          have qq661 := HeckeWeil.Money.payRight _ _ _ qq660 _ (@HeckeWeil.Money.payLeft 5908 _ qq617 qq620 qq343 (@HeckeWeil.Money.payLeft 5908 qq434 qq615 qq616 qq343
                                            (@HeckeWeil.Money.payLeaf 0 5908 qq343)))
                                          have qq662 := HeckeWeil.Money.payRight _ _ _ qq609 _ (@HeckeWeil.Money.payLeft 11816 _ qq606 qq623 qq15 (@HeckeWeil.Money.payRight 11816 _ _ _ qq15 (@HeckeWeil.Money.payLeaf 5896184 11816 qq15)))
                                          let qq663 := qq434 + qq616
                                          let qq664 := qq663 + qq620
                                          let qq665 := qq660 + qq664
                                          have qq666 := HeckeWeil.Money.payScale 5908 2 (qq649 + qq665) (qq625 + qq665) qq15 (HeckeWeil.Money.payLeft _ _ _ qq665 _ qq662)
                                          have qq668 := HeckeWeil.Money.payRight _ _ _ qq609 _ (@HeckeWeil.Money.payLeft 5908 _ qq606 qq623 _ (@HeckeWeil.Money.payLeft 5908 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 5908 _)))
                                          have qq670 := HeckeWeil.Money.payLeft _ _ _ qq664 _ (@HeckeWeil.Money.payLeft 5908 _ qq646 qq659 _ (@HeckeWeil.Money.payRight 5908 _ _ qq645 _ (@HeckeWeil.Money.payLeaf 0 5908 _)))
                                          let qq671 := HeckeWeil.Money.scale 0 (log 1) + HeckeWeil.Money.scale 5908000 qq15 + qq623
                                          let qq672 := qq609 + qq671
                                          have qq673 := HeckeWeil.Money.payLeaf 27724 11816 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                          have qq674 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeft _ _ _ qq607 _ qq673)
                                          let qq675 := qq645 + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0))
                                          let qq676 := qq675 + qq659
                                          let qq677 := qq676 + qq664
                                          have qq678 := HeckeWeil.Money.payLeft _ _ _ qq677 _ (HeckeWeil.Money.payLeft _ _ _ qq671 _ qq674)
                                          let qq679 := HeckeWeil.Money.scale 6931 1 + (HeckeWeil.Money.scale 39540 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq607)
                                          have qq680 := HeckeWeil.Money.payScale 5908 2 (qq672 + qq677) (qq679 + qq671 + qq677) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq678
                                          have qq681 := HeckeWeil.Money.payRight _ _ _ qq679 _ (@HeckeWeil.Money.payLeft 5908 _ qq606 qq623 _ (@HeckeWeil.Money.payLeft 5908 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 5908 _)))
                                          have qq682 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq680 (HeckeWeil.Money.payLeft _ _ _ qq677 _ qq681)
                                          have qq685 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 39540 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 578393200 qq20)
                                          have qq686 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ qq685
                                          have qq687 := HeckeWeil.Money.payLeft _ _ _ qq677 _ (HeckeWeil.Money.payLeft _ _ _ qq624 _ qq686)
                                          have qq688 := HeckeWeil.Money.payRight _ _ _ qq663 _ (@HeckeWeil.Money.payRight 578393200 qq619 _ qq618 qq35 (@HeckeWeil.Money.payLeaf 578393200 578393200 qq35))
                                          let qq689 := HeckeWeil.Money.scale 39540 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq143
                                          let qq690 := HeckeWeil.Money.scale 6931 1 + qq689
                                          let qq691 := qq690 + qq624
                                          have qq692 := HeckeWeil.Money.payRight _ _ _ qq691 _ (HeckeWeil.Money.payRight _ _ _ qq676 _ qq688)
                                          have qq694 := HeckeWeil.Money.payRight _ _ _ qq434 _ (HeckeWeil.Money.payLeaf 0 5908 qq344)
                                          let qq695 := HeckeWeil.Money.scale 1156786400 qq35
                                          let qq696 := qq618 + qq695
                                          have qq697 := HeckeWeil.Money.payRight _ _ _ qq676 _ (HeckeWeil.Money.payLeft _ _ _ qq696 _ qq694)
                                          have qq698 := HeckeWeil.Money.payRight _ _ _ qq675 _ (@HeckeWeil.Money.payRight 5908 qq424 _ qq612 qq342 (HeckeWeil.Money.payLeaf 0 5908 qq342))
                                          have qq699 := HeckeWeil.Money.payLeft _ _ _ (qq434 + qq482 + qq696) _ qq698
                                          have qq700 := HeckeWeil.Money.payLeft _ _ _ qq482 _ (HeckeWeil.Money.payLeaf 0 5908 qq343)
                                          let qq701 := qq675 + qq613
                                          have qq702 := HeckeWeil.Money.payRight _ _ _ qq701 _ (HeckeWeil.Money.payLeft _ _ _ qq696 _ qq700)
                                          have qq703 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq691 _ qq699) (HeckeWeil.Money.payRight _ _ _ qq691 _ qq702)
                                          have qq705 := HeckeWeil.Money.payLeft _ _ _ qq695 _ (HeckeWeil.Money.payLeaf 0 5908 qq330)
                                          let qq706 := qq615 + qq482
                                          have qq707 := HeckeWeil.Money.payRight _ _ _ qq701 _ (HeckeWeil.Money.payRight _ _ _ qq706 _ qq705)
                                          have qq708 := HeckeWeil.Money.payLeaf 0 5908 (log (HeckeWeil.Money.NormLemma.qp 3 0))
                                          have qq709 := HeckeWeil.Money.payLeft _ _ _ qq613 _ (HeckeWeil.Money.payRight _ _ _ qq645 _ qq708)
                                          let qq710 := qq494 + qq695
                                          have qq711 := HeckeWeil.Money.payLeft _ _ _ (qq706 + qq710) _ qq709
                                          have qq712 := HeckeWeil.Money.payRight _ _ _ qq691 _ (@HeckeWeil.Money.payRight 5908 _ _ qq647 qq344 (@HeckeWeil.Money.payLeft 5908 qq706 qq617 qq710 qq344
                                            (@HeckeWeil.Money.payRight 5908 qq482 qq616 qq615 qq344 (HeckeWeil.Money.payLeaf 0 5908 qq344))))
                                          have qq713 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq691 _ qq711) qq712
                                          let qq715 := qq647 + (qq617 + qq710)
                                          have qq716 := HeckeWeil.Money.payLeft _ _ _ qq715 _ (@HeckeWeil.Money.payLeft 6931 _ qq690 qq624 _ (@HeckeWeil.Money.payLeft 6931 _ _ qq689 _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
                                          let qq717 := HeckeWeil.Money.scale 0 1 + qq689
                                          let qq718 := qq717 + qq624 + qq715
                                          have qq719 := HeckeWeil.Money.payScale 1 6931 qq718 (qq691 + qq715) 1 qq716
                                          have qq720 := HeckeWeil.Money.payLeaf 39540 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                          have qq721 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ qq143 _ qq720)
                                          have qq722 := HeckeWeil.Money.payLeft _ _ _ qq715 _ (HeckeWeil.Money.payLeft _ _ _ qq624 _ qq721)
                                          let qq723 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 49540 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq143)
                                          let qq724 := qq723 + qq624
                                          have qq725 := HeckeWeil.Money.payScale 1 10000 qq718 (qq724 + qq715) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq722
                                          have qq728 := HeckeWeil.Money.payRight _ _ _ qq647 _ (@HeckeWeil.Money.payRight 578393200 _ qq710 qq617 qq35 (@HeckeWeil.Money.payRight 578393200 qq619 qq695 qq494 qq35
                                            (@HeckeWeil.Money.payLeaf 578393200 578393200 qq35)))
                                          let qq730 := qq617 + (qq494 + qq619)
                                          let qq731 := qq647 + qq730
                                          have qq732 := HeckeWeil.Money.payLeft _ _ _ qq731 _ (@HeckeWeil.Money.payLeft 578393200 qq723 _ qq626 qq20 (@HeckeWeil.Money.payRight 578393200 _ _ _ qq20
                                            (@HeckeWeil.Money.payRight 578393200 qq143 qq607 _ qq20 (HeckeWeil.Money.payLeaf 0 578393200 qq20))))
                                          have qq734 := HeckeWeil.Money.payLeaf 49540 5908 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                          have qq735 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ qq607 _ qq734)
                                          let qq736 := qq614 + qq730
                                          have qq737 := HeckeWeil.Money.payLeft _ _ _ qq736 _ (HeckeWeil.Money.payLeft _ _ _ qq626 _ qq735)
                                          let qq738 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 49540 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq607) + qq626
                                          let qq739 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 55448 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq607) + qq626
                                          have qq740 := HeckeWeil.Money.payScale 5908 1 (qq738 + qq736) (qq739 + qq736) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq737
                                          have qq741 := HeckeWeil.Money.payRight _ _ _ qq614 _ (@HeckeWeil.Money.payRight 5908 _ qq620 qq617 qq330 (@HeckeWeil.Money.payLeft 5908 qq494 qq618 qq619 qq330
                                            (HeckeWeil.Money.payLeaf 0 5908 qq330)))
                                          have qq742 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq740 (HeckeWeil.Money.payRight _ _ _ qq739 _ qq741)
                                          have qq744 := HeckeWeil.Money.payLeaf 27724 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                          have qq745 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ qq607 _ qq744)
                                          have qq746 := HeckeWeil.Money.payLeft _ _ _ qq622 _ (HeckeWeil.Money.payLeft _ _ _ qq626 _ qq745)
                                          have qq747 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + qq608 + qq626 + qq622) (qq739 + qq622) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq746
                                          have qq748 := HeckeWeil.Money.payLeft _ _ _ qq622 _ (@HeckeWeil.Money.payLeft 6931 _ qq609 qq626 _ (@HeckeWeil.Money.payLeft 6931 _ _ qq608 _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
                                          have qq753 := fun (qq588 : qq15 = qq338) (qq589 : qq9 = qq339) (qq590 : qq12 = qq340) (qq591 : qq341 = HeckeWeil.Money.scale 1000 qq15) (qq592 : qq342 = -qq341)
                                            (qq593 : qq343 = HeckeWeil.Money.scale 2 qq15) (qq594 : log 1 = 0) (qq595 : log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1)
                                            (qq596 : qq35 = qq20) (qq597 : qq344 = qq345) (qq598 : qq330 = qq346) (qq599 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                            (qq600 : qq35 ≤ qq5) (qq601 : 0 < qq20) (qq602 : qq12 ≤ qq331) => have qq629 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq627 (HeckeWeil.Money.payLeft _ _ _ qq622 _ qq628)
                                            (HeckeWeil.Money.flipEq _ _ qq588) :); have qq638 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ qq622 _ qq632) qq637 (HeckeWeil.Money.weakenEq _ _ qq589) :);
                                            have qq643 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq639 (HeckeWeil.Money.payRight _ _ _ qq642 _ qq641) (HeckeWeil.Money.flipEq _ _ qq590) :); have qq652 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq650
                                            (HeckeWeil.Money.payRight _ _ _ qq649 _ qq651) (HeckeWeil.Money.flipEq _ _ qq591) :); have qq653 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq629 qq638)
                                            (HeckeWeil.Money.stepLL _ _ _ qq643 qq652) :); have qq658 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq649 _ qq655) qq657 (@HeckeWeil.Money.weakenEq qq342 _ qq592) :);
                                            have qq667 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq649 _ qq661) qq666 (HeckeWeil.Money.weakenEq _ _ qq593) :); have qq669 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                            (HeckeWeil.Money.payLeft _ _ _ qq665 _ qq668) (@HeckeWeil.Money.payZero 5908 _) (HeckeWeil.Money.weakenEq _ _ qq594) :); have qq683 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                            (HeckeWeil.Money.payRight _ _ _ qq672 _ qq670) qq682 (@HeckeWeil.Money.weakenEq _ _ qq595) :); have qq684 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq658 qq667)
                                            (HeckeWeil.Money.stepLL _ _ _ qq669 qq683) :); have qq693 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq687 qq692 (HeckeWeil.Money.flipEq _ _ qq596) :); have qq704 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                            (HeckeWeil.Money.payRight _ _ _ qq691 _ qq697) qq703 (HeckeWeil.Money.weakenEq _ _ qq597) :); have qq714 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq691 _ qq707) qq713
                                            (HeckeWeil.Money.weakenEq _ _ qq598) :); have qq726 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq719 qq725 qq599 :); have qq727 := (HeckeWeil.Money.stepLT _ _ _
                                            (HeckeWeil.Money.stepLL _ _ _ qq693 qq704) (HeckeWeil.Money.stepLT _ _ _ qq714 qq726) :); have qq729 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq724 _ qq728)
                                            (@HeckeWeil.Money.payLeft 578393200 qq724 _ _ qq5 (@HeckeWeil.Money.payRight 578393200 qq624 qq626 qq723 qq5 (HeckeWeil.Money.payRight _ _ _ qq606 _ qq605))) qq600 :);
                                            have qq733 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 578393200 _) qq732 qq601 :); have qq743 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                            (@HeckeWeil.Money.payRight 5908 _ qq731 _ qq12 (@HeckeWeil.Money.payLeft 5908 qq614 qq647 qq730 qq12 (HeckeWeil.Money.payLeft _ _ _ qq613 _ qq640))) qq742 qq602 :); have qq752 := (fun
                                            (qq603 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have qq749 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq747 qq748 qq603 :); have qq750 := (HeckeWeil.Money.stepTT _ _ _
                                            (HeckeWeil.Money.stepLT _ _ _ qq729 qq733) (HeckeWeil.Money.stepLT _ _ _ qq743 qq749) :); have qq751 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq653 qq684)
                                            (HeckeWeil.Money.stepTT _ _ _ qq727 qq750) :); (HeckeWeil.Money.crash _ qq751 :) :); (HeckeWeil.Money.refuteLt _ _ qq752 :)
                                          have qq754 := HeckeWeil.Money.DB.evenPos _ 1000 (HeckeWeil.Money.Translate.yes _ _ qq166 hp)
                                          have qq755 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame qq276) qq754
                                          have qq756 := HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.Translate.yes _ _ qq166 hp)
                                          have qq757 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 3 0 qq278) (HeckeWeil.Money.DB.mulPP _ _ qq755 qq756)
                                          have qq758 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ qq755 qq756)
                                          have qq759 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                          have qq760 := HeckeWeil.Money.protectCut _ qq587 (HeckeWeil.Money.protectCut _ qq753) (@HeckeWeil.Money.Bridge.tangent _ qq20 qq38 (@HeckeWeil.Money.Bridge.right qq20) 128 qq203)
                                            (HeckeWeil.Money.DB.mulLogP _ _ qq203) qq203 (HeckeWeil.Money.DB.mulLogP _ _ qq757) qq758 qq226 (HeckeWeil.Money.DB.rpLog _ _ _ qq146 qq147) (@HeckeWeil.Money.DB.logPosLe _ qq19
                                            (@exp_pos _) qq202) (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower log_one (@log_exp _) qq759 (HeckeWeil.Money.DB.powLog qq7 2)
                                            (log_inv qq276) (HeckeWeil.Money.DB.powLog qq7 1000) (log_inv qq8) (HeckeWeil.Money.DB.powLog qq7 19) (HeckeWeil.Money.DB.powLog qq4 100) HeckeWeil.Money.DB.onePos
                                          have qq764 := HeckeWeil.Money.payLeft _ _ _ qq50 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ qq16 _ qq570)
                                          let qq765 := qq34 + qq250
                                          have qq766 := HeckeWeil.Money.payLeft _ _ _ qq765 _ (HeckeWeil.Money.payRight _ _ _ qq267 _ qq764)
                                          have qq767 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000000521993150856719602952816647800332436373504 1179418683747972714364056389358508620906496
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                          have qq768 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq21 _ qq767)
                                          have qq769 := HeckeWeil.Money.payLeft _ _ _ qq765 _ (HeckeWeil.Money.payLeft _ _ _ qq51 _ qq768)
                                          let qq770 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000001701411834604692317316873037158841057280000
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq21) + qq51
                                          have qq771 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (qq267 + qq51 + qq765) (qq770 + qq765) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq769
                                          have qq772 := HeckeWeil.Money.payLeft _ _ _ qq43 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ qq36 _ qq172)
                                          have qq773 := HeckeWeil.Money.payRight _ _ _ qq770 _ (HeckeWeil.Money.payRight _ _ _ qq34 _ qq772)
                                          let qq788 := HeckeWeil.Money.scale 118160 qq15
                                          have qq789 := HeckeWeil.Money.payRight _ _ _ qq788 _ (HeckeWeil.Money.payLeaf 0 590800 qq5)
                                          have qq790 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5908 (log 1)) _ qq789
                                          let qq791 := HeckeWeil.Money.scale 590800 qq20
                                          let qq792 := HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq791
                                          let qq793 := HeckeWeil.Money.scale 6931 1 + qq792
                                          let qq794 := HeckeWeil.Money.scale 5908 qq25
                                          let qq795 := qq611 + qq794
                                          let qq796 := qq604 + qq795
                                          let qq797 := HeckeWeil.Money.scale 5908 qq28
                                          let qq798 := HeckeWeil.Money.scale 5908 qq31
                                          let qq799 := HeckeWeil.Money.scale 590800 qq35
                                          let qq800 := HeckeWeil.Money.scale 5908 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + qq799
                                          let qq801 := qq797 + qq798 + qq800
                                          let qq802 := qq796 + qq801
                                          have qq803 := HeckeWeil.Money.payLeft _ _ _ qq802 _ (HeckeWeil.Money.payRight _ _ _ qq793 _ qq790)
                                          let qq804 := qq788 + qq47
                                          let qq805 := HeckeWeil.Money.scale 5908 (log 1) + qq804
                                          let qq806 := qq793 + qq805
                                          let qq807 := HeckeWeil.Money.scale 5908 (log 1) + (qq788 + HeckeWeil.Money.scale 590800 qq5)
                                          have qq808 := HeckeWeil.Money.payScale 5908 100 (qq806 + qq802) (qq793 + qq807 + qq802) qq5 qq803
                                          have qq809 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5908 (log 1)) _ (@HeckeWeil.Money.payLeft 5908 qq788 _ qq47 qq15 (@HeckeWeil.Money.payLeaf 118160 5908 qq15))
                                          have qq810 := HeckeWeil.Money.payLeft _ _ _ qq802 _ (HeckeWeil.Money.payRight _ _ _ qq793 _ qq809)
                                          have qq812 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5908 (log 1)) _ (@HeckeWeil.Money.payLeft 112252 _ _ qq47 qq15 (@HeckeWeil.Money.payLeaf 124068 112252 qq15))
                                          let qq813 := qq64 + qq795 + qq801
                                          have qq814 := HeckeWeil.Money.payLeft _ _ _ qq813 _ (HeckeWeil.Money.payRight _ _ _ qq793 _ qq812)
                                          let qq815 := qq793 + (HeckeWeil.Money.scale 5908 (log 1) + (HeckeWeil.Money.scale 124068 qq15 + qq47))
                                          let qq816 := qq793 + (HeckeWeil.Money.scale 5908 (log 1) + (HeckeWeil.Money.scale 236320 qq15 + qq47))
                                          have qq817 := HeckeWeil.Money.payScale 5908 19 (qq815 + qq813) (qq816 + qq813) qq15 qq814
                                          have qq819 := HeckeWeil.Money.payRight _ _ _ qq816 _ (@HeckeWeil.Money.payLeft 5908 _ qq796 qq801 qq9 (@HeckeWeil.Money.payLeft 5908 qq64 qq604 qq795 qq9 (HeckeWeil.Money.payLeaf 0 5908 qq9)))
                                          have qq820 := HeckeWeil.Money.payRight _ _ _ qq816 _ (@HeckeWeil.Money.payLeft 5908 qq796 _ qq801 qq12 (@HeckeWeil.Money.payRight 5908 qq795 _ qq604 qq12
                                            (@HeckeWeil.Money.payLeft 5908 qq611 qq645 qq794 qq12 (HeckeWeil.Money.payLeaf 5908 5908 qq12))))
                                          have qq823 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5908 (log 1)) _ (@HeckeWeil.Money.payLeft 118160 qq788 _ qq47 qq15 (@HeckeWeil.Money.payLeaf 118160 118160 qq15))
                                          let qq824 := qq604 + (qq645 + qq794)
                                          let qq825 := qq824 + qq801
                                          have qq826 := HeckeWeil.Money.payLeft _ _ _ qq825 _ (HeckeWeil.Money.payRight _ _ _ qq793 _ qq823)
                                          have qq827 := HeckeWeil.Money.payScale 5908 20 (qq806 + qq825) (qq816 + qq825) qq15 qq826
                                          have qq828 := HeckeWeil.Money.payLeft _ _ _ qq801 _ (@HeckeWeil.Money.payRight 5908 _ _ qq604 qq25 (@HeckeWeil.Money.payRight 5908 qq794 _ qq645 qq25 (@HeckeWeil.Money.payLeaf 5908 5908 qq25)))
                                          have qq830 := HeckeWeil.Money.payRight _ _ _ (qq604 + (qq645 + HeckeWeil.Money.scale 11816 qq25)) _ (@HeckeWeil.Money.payLeft 5908 _ _ qq800 qq28 (@HeckeWeil.Money.payLeft 5908 qq93 qq797 qq798 qq28
                                            (@HeckeWeil.Money.payLeaf 0 5908 qq28)))
                                          let qq831 := qq93 + qq798
                                          let qq832 := qq831 + qq800
                                          have qq833 := HeckeWeil.Money.payLeft _ _ _ qq832 _ (@HeckeWeil.Money.payRight 5908 _ _ qq604 qq25 (@HeckeWeil.Money.payRight 5908 qq794 _ qq645 qq25 (@HeckeWeil.Money.payLeaf 5908 5908 qq25)))
                                          have qq834 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq806 _ qq833)
                                          have qq836 := HeckeWeil.Money.payLeft _ _ _ (qq824 + qq832) _ (@HeckeWeil.Money.payRight 5908 _ qq805 qq793 _ (@HeckeWeil.Money.payLeft 5908 _ _ qq804 _ (@HeckeWeil.Money.payLeaf 0 5908 _)))
                                          let qq838 := HeckeWeil.Money.scale 0 (log 1) + qq804
                                          let qq839 := qq793 + qq838
                                          have qq840 := HeckeWeil.Money.payRight _ _ _ qq839 _ (@HeckeWeil.Money.payRight 5908 _ qq832 qq824 _ (@HeckeWeil.Money.payRight 5908 _ qq800 qq831 _
                                            (@HeckeWeil.Money.payLeft 5908 _ _ qq799 _ qq708)))
                                          let qq841 := qq824 + (qq831 + (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + qq799))
                                          have qq842 := HeckeWeil.Money.payLeft _ _ _ qq841 _ (@HeckeWeil.Money.payLeft 11816 qq793 _ qq838 _ (@HeckeWeil.Money.payRight 11816 qq792 _ _ _ (@HeckeWeil.Money.payLeft 11816 _ _ qq791 _ qq673)))
                                          let qq843 := HeckeWeil.Money.scale 6931 1 + (HeckeWeil.Money.scale 39540 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq791)
                                          let qq844 := qq843 + qq838
                                          have qq845 := HeckeWeil.Money.payScale 5908 2 (qq839 + qq841) (qq844 + qq841) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq842
                                          have qq846 := HeckeWeil.Money.payLeft _ _ _ qq804 _ (HeckeWeil.Money.payLeaf 0 5908 (log 1))
                                          have qq847 := HeckeWeil.Money.payLeft 5908 qq844 (qq843 + qq805) qq841 (log 1) (HeckeWeil.Money.payRight _ _ _ qq843 _ qq846)
                                          have qq850 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 39540 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 590800 qq20)
                                          have qq851 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ qq850
                                          have qq852 := HeckeWeil.Money.payLeft _ _ _ qq841 _ (HeckeWeil.Money.payLeft _ _ _ qq805 _ qq851)
                                          have qq853 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ (HeckeWeil.Money.payLeaf 590800 590800 qq35)
                                          have qq854 := HeckeWeil.Money.payRight _ _ _ qq824 _ (HeckeWeil.Money.payRight _ _ _ qq831 _ qq853)
                                          let qq855 := qq690 + qq805
                                          have qq857 := HeckeWeil.Money.payRight _ _ _ qq93 _ (HeckeWeil.Money.payLeaf 0 5908 qq31)
                                          let qq858 := HeckeWeil.Money.scale 1181600 qq35
                                          let qq859 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + qq858
                                          have qq860 := HeckeWeil.Money.payRight _ _ _ qq824 _ (HeckeWeil.Money.payLeft _ _ _ qq859 _ qq857)
                                          let qq861 := HeckeWeil.Money.scale 5908 (log (HeckeWeil.Money.NormLemma.qp 3 0)) + qq858
                                          have qq862 := HeckeWeil.Money.payRight 5908 qq859 qq861 (qq93 + qq157) (log (HeckeWeil.Money.NormLemma.qp 3 0)) (HeckeWeil.Money.payLeft _ _ _ qq858 _ qq708)
                                          have qq863 := HeckeWeil.Money.payRight _ _ _ qq855 _ (HeckeWeil.Money.payRight _ _ _ qq824 _ qq862)
                                          have qq864 := HeckeWeil.Money.payLeft _ _ _ qq157 _ (HeckeWeil.Money.payLeaf 0 5908 qq28)
                                          have qq865 := HeckeWeil.Money.payRight _ _ _ qq824 _ (HeckeWeil.Money.payLeft _ _ _ qq861 _ qq864)
                                          have qq866 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq863 (HeckeWeil.Money.payRight _ _ _ qq855 _ qq865)
                                          have qq868 := HeckeWeil.Money.payLeft _ _ _ qq689 _ (HeckeWeil.Money.payLeaf 0 6931 1)
                                          let qq869 := qq797 + qq157
                                          let qq870 := qq824 + (qq869 + qq861)
                                          have qq871 := HeckeWeil.Money.payLeft _ _ _ qq870 _ (HeckeWeil.Money.payLeft _ _ _ qq805 _ qq868)
                                          let qq872 := qq717 + qq805 + qq870
                                          have qq873 := HeckeWeil.Money.payScale 1 6931 qq872 (qq855 + qq870) 1 qq871
                                          let qq876 := qq723 + qq805
                                          have qq877 := HeckeWeil.Money.payRight _ _ _ qq876 _ (@HeckeWeil.Money.payRight 590800 _ _ qq824 qq35 (@HeckeWeil.Money.payRight 590800 qq800 qq861 qq869 qq35
                                            (@HeckeWeil.Money.payRight 590800 qq799 qq858 _ qq35 (HeckeWeil.Money.payLeaf 590800 590800 qq35))))
                                          let qq879 := qq869 + qq800
                                          let qq880 := qq824 + qq879
                                          have qq881 := HeckeWeil.Money.payLeft _ _ _ qq880 _ (@HeckeWeil.Money.payLeft 590800 qq723 _ qq807 qq20 (@HeckeWeil.Money.payRight 590800 _ _ _ qq20
                                            (@HeckeWeil.Money.payRight 590800 qq143 qq791 _ qq20 (HeckeWeil.Money.payLeaf 0 590800 qq20))))
                                          have qq883 := HeckeWeil.Money.payLeft _ _ _ qq879 _ (@HeckeWeil.Money.payRight 5908 qq795 _ qq604 qq12 (@HeckeWeil.Money.payLeft 5908 qq611 qq645 qq794 qq12
                                            (HeckeWeil.Money.payLeaf 5908 5908 qq12)))
                                          let qq884 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 49540 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq791) + qq807
                                          have qq885 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ qq791 _ qq734)
                                          let qq886 := qq796 + qq879
                                          have qq887 := HeckeWeil.Money.payLeft _ _ _ qq886 _ (HeckeWeil.Money.payLeft _ _ _ qq807 _ qq885)
                                          let qq888 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 55448 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + qq791) + qq807
                                          have qq889 := HeckeWeil.Money.payScale 5908 1 (qq884 + qq886) (qq888 + qq886) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq887
                                          have qq890 := HeckeWeil.Money.payRight _ _ _ qq796 _ (@HeckeWeil.Money.payLeft 5908 qq869 _ qq800 qq31 (@HeckeWeil.Money.payRight 5908 qq157 qq798 qq797 qq31 (HeckeWeil.Money.payLeaf 0 5908 qq31)))
                                          have qq891 := HeckeWeil.Money.payPlus _ _ _ _ _ _ qq889 (HeckeWeil.Money.payRight _ _ _ qq888 _ qq890)
                                          have qq893 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ qq791 _ qq744)
                                          have qq894 := HeckeWeil.Money.payLeft _ _ _ qq802 _ (HeckeWeil.Money.payLeft _ _ _ qq807 _ qq893)
                                          have qq895 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + qq792 + qq807 + qq802) (qq888 + qq802) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq894
                                          have qq900 := fun (qq774 : qq15 = qq338) (qq775 : qq9 = qq339) (qq776 : qq12 = qq340) (qq777 : qq25 = HeckeWeil.Money.scale 20 qq15) (qq778 : qq28 = -qq25) (qq779 : log 1 = 0) (qq780 : log
                                            (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (qq781 : qq35 = qq20) (qq782 : qq31 = log (HeckeWeil.Money.NormLemma.qp 3 0) + qq28)
                                            (qq783 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (qq784 : qq35 ≤ qq5) (qq785 : 0 < qq20) (qq786 : qq12 < HeckeWeil.Money.scale 1 (log
                                            (HeckeWeil.Money.NormLemma.qp 1 0)) + qq31) => have qq811 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq808 qq810 (HeckeWeil.Money.flipEq _ _ qq774) :); have qq818 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                            (@HeckeWeil.Money.payRight 5908 _ qq802 _ qq9 (@HeckeWeil.Money.payLeft 5908 _ qq796 qq801 qq9 (@HeckeWeil.Money.payLeft 5908 qq64 qq604 qq795 qq9 (HeckeWeil.Money.payLeaf 0 5908 qq9)))) qq817
                                            (HeckeWeil.Money.weakenEq _ _ qq775) :); have qq821 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ qq819) qq820 (HeckeWeil.Money.flipEq _ _ qq776) :);
                                            have qq822 := (HeckeWeil.Money.stepLL _ _ _ qq811 (HeckeWeil.Money.stepLL _ _ _ qq818 qq821) :); have qq829 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq827
                                            (HeckeWeil.Money.payRight _ _ _ qq806 _ qq828) (HeckeWeil.Money.flipEq _ _ qq777) :); have qq835 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq806 _ qq830) qq834
                                            (@HeckeWeil.Money.weakenEq qq28 _ qq778) :); have qq837 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq836 (@HeckeWeil.Money.payZero 5908 _) (HeckeWeil.Money.weakenEq _ _ qq779) :);
                                            have qq848 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq840 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq845 qq847) (@HeckeWeil.Money.weakenEq _ _ qq780) :); have qq849 := (HeckeWeil.Money.stepLL _ _ _
                                            (HeckeWeil.Money.stepLL _ _ _ qq829 qq835) (HeckeWeil.Money.stepLL _ _ _ qq837 qq848) :); have qq856 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq852 (HeckeWeil.Money.payRight _ _ _ qq855 _ qq854)
                                            (HeckeWeil.Money.flipEq _ _ qq781) :); have qq867 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ qq855 _ qq860) qq866 (@HeckeWeil.Money.weakenEq qq31 _ qq782) :);
                                            have qq874 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq873 (@HeckeWeil.Money.payScale 1 10000 qq872 _ _ (@HeckeWeil.Money.payLeft 10000 _ _ qq870 _
                                            (@HeckeWeil.Money.payLeft 10000 qq717 qq723 qq805 _ qq721))) qq783 :); have qq875 := (HeckeWeil.Money.stepLT _ _ _ qq856 (HeckeWeil.Money.stepLT _ _ _ qq867 qq874) :);
                                            have qq878 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq877 (@HeckeWeil.Money.payLeft 590800 qq876 _ _ qq5 (@HeckeWeil.Money.payRight 590800 qq805 qq807 qq723 qq5 qq790)) qq784 :);
                                            have qq882 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 590800 _) qq881 qq785 :); have qq892 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                            (HeckeWeil.Money.payRight _ _ _ qq884 _ qq883) qq891 qq786 :); have qq899 := (fun (qq787 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                            have qq896 := (HeckeWeil.Money.payLt _ _ _ _ _ _ qq895 (@HeckeWeil.Money.payLeft 6931 _ _ qq802 _ (@HeckeWeil.Money.payLeft 6931 _ qq793 qq807 _ (@HeckeWeil.Money.payLeft 6931 _ _ qq792 _
                                            (HeckeWeil.Money.payLeaf 0 6931 1)))) qq787 :); have qq897 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ qq878 qq882) (HeckeWeil.Money.stepTT _ _ _ qq892 qq896) :);
                                            have qq898 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ qq822 qq849) (HeckeWeil.Money.stepTT _ _ _ qq875 qq897) :); (HeckeWeil.Money.crash _ qq898 :) :);
                                            (HeckeWeil.Money.refuteLt _ _ qq899 :)
                                          have qq904 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                          have qq905 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ qq21 _ qq904)
                                          have qq906 := HeckeWeil.Money.payLeft _ _ _ qq45 _ (HeckeWeil.Money.payLeft _ _ _ qq51 _ qq905)
                                          let qq907 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq22 + qq51 + qq45
                                          have qq908 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 qq907
                                            (qq770 + qq45) (log (HeckeWeil.Money.NormLemma.qp 1 0)) qq906
                                          have qq909 := HeckeWeil.Money.payLeaf 0 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
                                          have qq910 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq909
                                          have qq911 := HeckeWeil.Money.payLeft _ _ _ qq51 _ (HeckeWeil.Money.payLeft _ _ _ qq22 _ qq910)
                                          have qq912 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 qq907 qq52 1
                                            (HeckeWeil.Money.payLeft _ _ _ qq45 _ qq911)
                                          have qq913 := HeckeWeil.Money.payLt _ _ _ _ _ _ qq908 qq912 HeckeWeil.Money.LogConst.upper
                                          have qq917 := fun (qq1 : ¬qq3 ≤ 1 / Param.P p ^ 19) => have qq328 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ qq327 qq1) :); have qq761 := (HeckeWeil.Money.protectCut _ qq309
                                            (HeckeWeil.Money.NormLemma.rr qq280) qq328 (HeckeWeil.Money.protectCut _ qq336 qq760 qq274) :); have qq762 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right qq11) _ qq285 _
                                            (@HeckeWeil.Money.Bridge.dyadic _ qq30 qq31 (@HeckeWeil.Money.Bridge.right qq30) 1) qq274 qq761 :); have qq763 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                            (HeckeWeil.Money.payLeft _ _ _ qq251 _ qq262) qq272 qq762 :); have qq901 := (HeckeWeil.Money.protectCut _ qq900 (HeckeWeil.Money.DB.powLog qq4 100) (HeckeWeil.Money.DB.powLog qq7 19) (log_inv qq8)
                                            (HeckeWeil.Money.DB.powLog qq7 20) (log_inv qq24) log_one (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.DB.rpLog _ _ _ qq146 qq147)
                                            (HeckeWeil.Money.DB.mulLogP _ _ qq169) HeckeWeil.Money.LogConst.lower qq226 qq203 qq762 :); have qq902 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _
                                            (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ qq579 2) HeckeWeil.Money.DB.onePos qq901 :);
                                            have qq903 := (HeckeWeil.Money.payLe _ _ _ _ _ _ qq766 (HeckeWeil.Money.payPlus _ _ _ _ _ _ qq771 qq773) qq902 :); have qq914 := (HeckeWeil.Money.stepTT _ _ _ qq763
                                            (HeckeWeil.Money.stepLT _ _ _ qq903 qq913) :); have qq915 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ qq235 qq258) qq914 :); have qq916 := (HeckeWeil.Money.stepLT _ _ _
                                            (HeckeWeil.Money.stepLL _ _ _ qq88 qq135) (HeckeWeil.Money.stepLT _ _ _ qq229 qq915) :); (HeckeWeil.Money.crash _ qq916 :)
                                          exact Classical.byContradiction qq917)) m.le

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
