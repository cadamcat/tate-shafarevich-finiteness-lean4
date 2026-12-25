-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Rank
public import OAI.NumberTheory.ShaFiniteness.Jets.Padding
public import Mathlib.Analysis.Complex.Basic

/-!
## From local off-diagonal rank estimates to localization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC Finset Matrix Classical

variable {ι : Type*} [Fintype ι] {d : ℕ} (src dst : ι → Grid d)
  (A : Matrix ι ι ℂ) {ε R τ r : ℝ}

def Clustered (ε R τ : ℝ) : Prop :=
  ∃ label : Grid d → Grid d, (∀ t : Grid d, dist t.val (label t).val ≤ R) ∧
    ∃ F : Matrix ι ι ℂ,
      (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
      ∀ i j, ‖(if label (dst i) = label (src j) then 0 else A i j) - F i j‖ ≤ Real.exp (-τ)

lemma clustered_large (he : 0 ≤ ε) (hR : 1 ≤ R) : Clustered src dst A ε R τ := by
  refine ⟨fun _ => 0, fun t => ?_, 0, ?_, ?_⟩
  · simpa using (Pt.norm_le t.val).trans (by linarith : (1:ℝ)/2 ≤ R)
  · simpa using mul_nonneg he (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  · simp [(Real.exp_pos _).le]

lemma clustered_of_local (he : 0 < ε) (he' : ε < 1) (hR : 0 < R) (hR' : R ≤ 1)
    (hr : 0 < r) (hr' : 2*r ≤ buffer ε R)
    (hl : ∀ P : Pt, ∃ M : Matrix ι ι ℂ,
      (M.rank : ℝ) ≤ ε * r^2 / 8 * Fintype.card ι ∧
      ∀ i j, dist (dst i).val P ≤ r → buffer ε R / 2 ≤ dist (src j).val P →
        ‖A i j - M i j‖ ≤ Real.exp (-τ)) :
    Clustered src dst A ε R τ := by
  obtain ⟨l,s,hd,hs,hp⟩ := padding dst he he' hR hR'
  obtain ⟨n,_,f,hf,hn⟩ := grid_net hr (by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * r))
                                           let q3 := Real.log (R * ε)
                                           let q4 := HeckeWeil.Money.scale 6152000 (Real.log r) + HeckeWeil.Money.scale 6152000 q3
                                           let q5 := q2 + q4
                                           have q6 := HeckeWeil.Money.payLeaf 6152000 12304000 (Real.log 1)
                                           have q7 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 892633640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q6
                                           have q8 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 618684375884 1) _ q7
                                           let q9 := HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999 * (R * ε)))
                                           let q10 := HeckeWeil.Money.scale 6152000 (Real.log R) + (HeckeWeil.Money.scale 6152000 (Real.log ε) + q9)
                                           have q11 := HeckeWeil.Money.payLeft _ _ _ (q10 + (HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 6152000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q5 _ q8)
                                           have q12 := HeckeWeil.Money.payLe _ _ _ _ _ _ q11 (@HeckeWeil.Money.payZero 12304000 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
                                           have q13 := HeckeWeil.Money.payLeaf 0 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))
                                           have q14 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 6152000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q13
                                           have q15 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 618684375884 1 + (HeckeWeil.Money.scale 892633640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6152000
                                             (Real.log 1)) + q5) _ (HeckeWeil.Money.payRight _ _ _ q10 _ q14)
                                           have q16 := HeckeWeil.Money.payLeaf 6152000 6152000 (Real.log 1)
                                           have q17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 892633640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q16
                                           have q18 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 618684375884 1) _ q17
                                           have q19 := HeckeWeil.Money.payLeft _ _ _ (q10 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 6152000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q5 _ q18)
                                           have q20 := HeckeWeil.Money.payLeaf 0 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))
                                           have q21 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q20
                                           have q22 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q21
                                           let q23 := HeckeWeil.Money.scale 618684375884 1 + (HeckeWeil.Money.scale 892633640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 12304000 (Real.log 1)) + q5
                                           have q24 := HeckeWeil.Money.payRight _ _ _ q23 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q22)
                                           have q25 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q19 (HeckeWeil.Money.payNeg _ _ _ _ q24)
                                           have q26 := HeckeWeil.Money.payLe _ _ _ _ _ _ q15 q25 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 999999))
                                           have q27 := HeckeWeil.Money.payLeaf 892596728000 36912000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q28 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12304000 (Real.log 1)) _ q27
                                           have q29 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 618684375884 1) _ q28
                                           let q30 := q10 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0
                                             (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                           have q31 := HeckeWeil.Money.payLeft _ _ _ q30 _ (HeckeWeil.Money.payLeft _ _ _ q5 _ q29)
                                           let q32 := HeckeWeil.Money.scale 618684375884 1 + (HeckeWeil.Money.scale 892596728000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 12304000 (Real.log 1)) + q5
                                           have q33 := HeckeWeil.Money.payScale 6152000 6 (q32 + q30) (q23 + q30) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q31
                                           have q34 := HeckeWeil.Money.payLeaf 0 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))
                                           have q35 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q34
                                           have q36 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q35
                                           have q37 := HeckeWeil.Money.payRight _ _ _ q23 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q36)
                                           have q38 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))) _ q20
                                           have q39 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q38
                                           have q40 := HeckeWeil.Money.payRight _ _ _ q32 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q39)
                                           have q41 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q33 q37) q40 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 999999 1 6 15624 rfl))
                                           have q42 := HeckeWeil.Money.stepLL _ _ _ q12 (HeckeWeil.Money.stepLL _ _ _ q26 q41)
                                           have q43 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 618684375884 1 + (HeckeWeil.Money.scale 892596728000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 12304000
                                             (Real.log 1))) _ (@HeckeWeil.Money.payRight 6152000 _ q4 q2 q3 (@HeckeWeil.Money.payRight 6152000 _ _ _ q3 (@HeckeWeil.Money.payLeaf 0 6152000 q3)))
                                           have q44 := HeckeWeil.Money.payLeft _ _ _ (q10 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 6152000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))) _ q43
                                           let q45 := HeckeWeil.Money.scale 618684375884 1 + (HeckeWeil.Money.scale 892596728000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 12304000
                                             (Real.log 1)) + (q2 + (HeckeWeil.Money.scale 6152000 (Real.log r) + HeckeWeil.Money.scale 0 q3))
                                           have q46 := HeckeWeil.Money.payLeaf 6152000 6152000 (Real.log R)
                                           have q47 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6152000 (Real.log ε) + q9) _ q46
                                           have q48 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 6152000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q47
                                           have q49 := HeckeWeil.Money.payLeaf 6152000 6152000 (Real.log ε)
                                           have q50 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12304000 (Real.log R)) _ (HeckeWeil.Money.payLeft _ _ _ q9 _ q49)
                                           have q51 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 6152000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q50
                                           have q52 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q45 _ q48) (HeckeWeil.Money.payRight _ _ _ q45 _ q51)
                                           have q53 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ hR he)
                                           have q54 := HeckeWeil.Money.payLe _ _ _ _ _ _ q44 q52 (HeckeWeil.Money.weakenEq _ _ q53)
                                           let q55 := HeckeWeil.Money.scale 0 (Real.log r) + HeckeWeil.Money.scale 0 q3
                                           have q56 := HeckeWeil.Money.payLeaf 892590576000 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12304000 (Real.log 1)) _ q56
                                           have q58 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 618684375884 1) _ q57
                                           let q59 := HeckeWeil.Money.scale 12304000 (Real.log R) + (HeckeWeil.Money.scale 12304000 (Real.log ε) + q9) + (HeckeWeil.Money.scale 0 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                           have q60 := HeckeWeil.Money.payLeft _ _ _ q59 _ (HeckeWeil.Money.payLeft _ _ _ (q2 + q55) _ q58)
                                           have q61 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 618684375884 1 + (HeckeWeil.Money.scale 892596728000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 12304000
                                             (Real.log 1))) _ (@HeckeWeil.Money.payRight 6152000 q55 _ q2 _ (@HeckeWeil.Money.payLeft 6152000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6152000 _)))
                                           have q62 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q60 (HeckeWeil.Money.payLeft _ _ _ q59 _ q61)
                                           have q63 := HeckeWeil.Money.payLeaf 6152000 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * r))
                                           have q64 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 618684375884 1 + (HeckeWeil.Money.scale 892590576000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 12304000
                                             (Real.log 1))) _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q63)
                                           have q65 := HeckeWeil.Money.relax _ _ HeckeWeil.Money.DB.onePos
                                           have q70 := HeckeWeil.Money.payLeaf 0 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999 * (R * ε)))
                                           have q71 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12304000 (Real.log ε)) _ q70
                                           have q72 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12304000 (Real.log R)) _ q71
                                           have q73 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 6152000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q72
                                           let q74 := HeckeWeil.Money.scale 12304000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 * r))
                                           let q75 := HeckeWeil.Money.scale 618684375884 1 + (HeckeWeil.Money.scale 892590576000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 12304000 (Real.log 1)) + (q74 + q55)
                                           have q76 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 618684375884 1 + (HeckeWeil.Money.scale 892590576000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 12304000
                                             (Real.log 1))) _ (@HeckeWeil.Money.payRight 6152000 q55 _ q74 q3 (@HeckeWeil.Money.payRight 6152000 _ _ _ q3 (@HeckeWeil.Money.payLeaf 0 6152000 q3)))
                                           let q77 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999 * (R * ε)))
                                           let q78 := HeckeWeil.Money.scale 12304000 (Real.log R) + (HeckeWeil.Money.scale 12304000 (Real.log ε) + q77)
                                           let q79 := q78 + (HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 6152000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                           have q80 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 6152000 _ _ q75 _ (@HeckeWeil.Money.payRight 6152000 _ _ _ _ (@HeckeWeil.Money.payLeft 6152000 _ _ _ _ q13)))
                                             (HeckeWeil.Money.payLeft _ _ _ q79 _ q76)
                                           have q81 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 0 999999 (R * ε)) (HeckeWeil.Money.DB.mulPP _ _ hR he)
                                           have q82 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q81)
                                           have q83 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q75 _ q73) q80 q82
                                           let q85 := q74 + (HeckeWeil.Money.scale 0 (Real.log r) + HeckeWeil.Money.scale 6152000 q3)
                                           have q86 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 892590576000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 12304000 (Real.log 1)) _
                                             (HeckeWeil.Money.payLeaf 0 618684375884 1)
                                           have q87 := HeckeWeil.Money.payLeft _ _ _ q79 _ (HeckeWeil.Money.payLeft _ _ _ q85 _ q86)
                                           let q88 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 892590576000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 12304000 (Real.log 1)) + q85 + q79
                                           have q89 := HeckeWeil.Money.payScale 89263364 6931 q88 (HeckeWeil.Money.scale 618684375884 1 + (HeckeWeil.Money.scale 892590576000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 12304000 (Real.log 1)) + q85 + q79) 1 q87
                                           have q90 := HeckeWeil.Money.payLeaf 892590576000 892633640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q91 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12304000 (Real.log 1)) _ q90
                                           have q92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q91
                                           have q93 := HeckeWeil.Money.payLeft _ _ _ q79 _ (HeckeWeil.Money.payLeft _ _ _ q85 _ q92)
                                           let q94 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 1785224216000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 12304000 (Real.log 1)) + q85 + q79
                                           have q95 := HeckeWeil.Money.payScale 89263364 10000 q88 q94 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q93
                                           have q96 := HeckeWeil.Money.payLt _ _ _ _ _ _ q89 q95 HeckeWeil.Money.LogConst.lower
                                           have q97 := HeckeWeil.Money.payLeaf 892719346000 892504870000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q98 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12304000 (Real.log 1)) _ q97
                                           have q99 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q98
                                           have q100 := HeckeWeil.Money.payLeft _ _ _ q79 _ (HeckeWeil.Money.payLeft _ _ _ q85 _ q99)
                                           let q101 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 892719346000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 12304000 (Real.log 1)) + q85 + q79
                                           have q102 := HeckeWeil.Money.payScale 89250487 10000 q101 q94 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q100
                                           let q103 := HeckeWeil.Money.scale 618684375884 1 + (HeckeWeil.Money.scale 892719346000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 12304000 (Real.log 1)) + q85 + q79
                                           have q104 := HeckeWeil.Money.payScale 89250487 6932 q101 q103 1 (@HeckeWeil.Money.payLeft 618684375884 _ _ q79 _ (@HeckeWeil.Money.payLeft 618684375884 _ _ q85 _
                                             (@HeckeWeil.Money.payLeft 618684375884 _ _ _ _ (HeckeWeil.Money.payLeaf 0 618684375884 1))))
                                           have q105 := HeckeWeil.Money.payLt _ _ _ _ _ _ q102 q104 HeckeWeil.Money.LogConst.upper
                                           have q106 := HeckeWeil.Money.payLeaf 892633640000 85706000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                           have q107 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12304000 (Real.log 1)) _ q106
                                           have q108 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 618684375884 1) _ q107
                                           have q109 := HeckeWeil.Money.payLeft _ _ _ q79 _ (HeckeWeil.Money.payLeft _ _ _ q85 _ q108)
                                           let q110 := HeckeWeil.Money.scale 618684375884 1 + (HeckeWeil.Money.scale 892633640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 12304000 (Real.log 1)) + q85
                                           let q111 := q110 + q79
                                           have q112 := HeckeWeil.Money.payScale 2000 42853 q111 q103 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q109
                                           have q113 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 999999 0))) _ q34
                                           have q114 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999))) _ q113
                                           have q115 := HeckeWeil.Money.payRight _ _ _ q110 _ (HeckeWeil.Money.payRight _ _ _ q78 _ q114)
                                           let q116 := q78 + (HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 6152000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                           have q117 := HeckeWeil.Money.payScale 2000 3076 q111 (q110 + q116) (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)) q115
                                           have q118 := HeckeWeil.Money.LogConst.powBound 1 15624 42853 3076 rfl
                                           have q119 := HeckeWeil.Money.stepTL _ _ _ q105 (HeckeWeil.Money.payLe _ _ _ _ _ _ q112 q117 q118)
                                           have q120 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 618684375884 1 + (HeckeWeil.Money.scale 892633640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6152000
                                             (Real.log 1))) _ (@HeckeWeil.Money.payRight 6152000 _ q4 q74 _ (@HeckeWeil.Money.payLeft 6152000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6152000 _)))
                                           let q123 := q74 + q4
                                           have q124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12304000 (Real.log R)) _ (HeckeWeil.Money.payLeft _ _ _ q77 _ q49)
                                           have q125 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 6152000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q124
                                           have q126 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 618684375884 1 + (HeckeWeil.Money.scale 892633640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 6152000
                                             (Real.log 1)) + q123) _ q125
                                           have q127 := HeckeWeil.Money.payLt _ _ _ _ _ _ q126 (@HeckeWeil.Money.payLeft 6152000 _ _ _ _ (@HeckeWeil.Money.payLeft 6152000 _ _ q123 _ q18)) (HeckeWeil.Money.DB.logPosLt _ _ he he')
                                           have q128 := HeckeWeil.Money.payLeaf 12304000 6152000 (Real.log 1)
                                           have q129 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 892633640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q128
                                           have q130 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 618684375884 1) _ q129
                                           let q131 := HeckeWeil.Money.scale 6152000 (Real.log ε) + q77
                                           let q132 := HeckeWeil.Money.scale 6152000 (Real.log R) + q131 + (HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 6152000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0))))
                                           have q133 := HeckeWeil.Money.payLeft _ _ _ q132 _ (HeckeWeil.Money.payLeft _ _ _ q123 _ q130)
                                           have q134 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 6152000 _ _ _ _ (@HeckeWeil.Money.payLeft 6152000 _ _ _ _ (@HeckeWeil.Money.payLeft 6152000 _ _ _ _ q46))) q133
                                             (HeckeWeil.Money.DB.logPosLe _ _ hR hR')
                                           have q135 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6152000 (Real.log ε)) _ q70
                                           have q136 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6152000 (Real.log R)) _ q135
                                           have q137 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 0 999999)) + (HeckeWeil.Money.scale 6152000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 999999 0)) + HeckeWeil.Money.scale 6152000 (Real.log (HeckeWeil.Money.NormLemma.qp 15624 0)))) _ q136
                                           have q138 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 618684375884 1 + (HeckeWeil.Money.scale 892633640000 (Real.log
                                             (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 18456000 (Real.log 1)) + q5) _ q137
                                           have q139 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr r)
                                           have q140 := HeckeWeil.Money.Translate.rdiv (ε * R) ((10 ^ 6 : ℝ) :)
                                           have q141 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
                                           have q142 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
                                           have q143 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
                                           have q144 := HeckeWeil.Money.NormLemma.tr _ _ _ q141 (HeckeWeil.Money.NormLemma.tr _ _ _ q142 q143)
                                           have q145 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q144
                                           have q146 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q145) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
                                           have q147 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.ticomm ε R) q146
                                           have q148 := HeckeWeil.Money.NormLemma.ticomm (R * ε) (HeckeWeil.Money.NormLemma.qp 0 999999)
                                           have q149 := HeckeWeil.Money.NormLemma.tr _ _ _ q140 (HeckeWeil.Money.NormLemma.tr _ _ _ q147 q148)
                                           have q150 := HeckeWeil.Money.Translate.r_le _ (buffer ε R) _ _ q139 q149
                                           have q156 := fun (q1 : ¬r ≤ 1) => have q66 := (HeckeWeil.Money.stepLT _ _ _ q65 (HeckeWeil.Money.refuteLe _ _ q1) :); have q67 := (HeckeWeil.Money.DB.Same.pos
                                             (HeckeWeil.Money.DB.scaleSame 1 0 r) q66 :); have q68 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q67) :); have q69 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q62
                                             (HeckeWeil.Money.payLeft _ _ _ q59 _ q64) q68 :); have q84 := (HeckeWeil.Money.stepLL _ _ _ q54 (HeckeWeil.Money.stepLL _ _ _ q69 q83) :);
                                             have q121 := (HeckeWeil.Money.DB.logPosLt _ _ HeckeWeil.Money.DB.onePos (HeckeWeil.Money.refuteLe _ _ q1) :); have q122 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                             (@HeckeWeil.Money.payLeft 6152000 _ q110 q116 _ (@HeckeWeil.Money.payLeft 6152000 _ _ q85 _ q18)) (HeckeWeil.Money.payLeft _ _ _ q116 _ q120) q121 :);
                                             have q151 := (HeckeWeil.Money.DB.logPosLe _ _ q67 (HeckeWeil.Money.Translate.yes _ _ q150 hr') :); have q152 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 6152000 _ _ q132 _
                                             (@HeckeWeil.Money.payRight 6152000 q5 q123 _ _ (@HeckeWeil.Money.payLeft 6152000 q2 q74 q4 _ q63))) q138 q151 :); have q153 := (HeckeWeil.Money.stepTL _ _ _
                                             (HeckeWeil.Money.stepTT _ _ _ q122 q127) (HeckeWeil.Money.stepLL _ _ _ q134 q152) :); have q154 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q96 q119) q153 :);
                                             have q155 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q42 q84) q154 :); (HeckeWeil.Money.crash _ q155 :)
                                           exact byContradiction q156))
  let row i := f (dst i).val
  let O i j := if l (dst i) = l (src j) then 0 else A i j
  have part (a : Grid n) : ∃ B : Matrix ι ι ℂ,
      (B.rank : ℝ) ≤ ε * r^2 / 8 * Fintype.card ι ∧
      ∀ i ∉ s, row i = a → ∀ j, ‖O i j - B i j‖ ≤ Real.exp (-τ) := by
    obtain ⟨M,hM,hm⟩ := hl a.val
    let p j := ∃ t : Grid d, dist t.val a.val ≤ r ∧ l t = l (src j)
    let D := diagonal (fun j => if p j then (0:ℂ) else 1)
    refine ⟨M*D, (Nat.cast_le.mpr (rank_mul_le_left ..)).trans hM, ?_⟩
    intro i hi ha j
    have hi' : dist (dst i).val a.val ≤ r := by rw [← ha]; exact hf _
    have iff : p j ↔ l (dst i) = l (src j) := by
      refine ⟨?_, fun h => ⟨_,hi',h⟩⟩
      rintro ⟨t,ht,ht'⟩
      exact (hp i hi t ((dist_triangle_right _ _ a.val).trans (by linarith))).trans ht'
    by_cases heq : l (dst i) = l (src j)
    · simp [O,heq,D,iff,(Real.exp_pos _).le]
    have far : buffer ε R < dist (dst i).val (src j).val :=
      lt_of_not_ge (mt (hp i hi _) heq)
    simpa [O,heq,D,iff] using hm i j hi'
      (by linarith [dist_triangle_right (dst i).val (src j).val a.val])
  choose B hB h using part
  let T := Matrix.of fun i j => B (row i) i j
  let F := Matrix.of fun i j => if i ∈ s then O i j else T i j
  refine ⟨l,hd,F,?_,?_⟩
  · have hb := sum_le_sum (s := univ) fun a _ => hB a
    rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.cast_sum] at hb
    have hT := (Nat.cast_le.mpr (rank_rows row B)).trans hb
    have hT' : (T.rank : ℝ) ≤ ε / 2 * Fintype.card ι :=
      hT.trans (by (set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                    let q3 : ℝ := Nat.cast (Fintype.card ι)
                    have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q5 : ℝ := Nat.cast (Fintype.card (Grid n))
                    let q6 := r ^ 2
                    let q7 := ε * q5
                    let q8 := q6 * q7
                    let q9 := HeckeWeil.Money.scale 1 (Real.log q8)
                    let q10 := HeckeWeil.Money.scale 1 (Real.log q5) + q9
                    let q11 := q3 * q8
                    let q12 := HeckeWeil.Money.scale 1 (Real.log q11)
                    let q13 := HeckeWeil.Money.NormLemma.qp 0 7 * q11
                    let q14 := Real.log q13
                    let q15 := q10 + (q12 + HeckeWeil.Money.scale 1 q14)
                    let q16 := Real.log q6⁻¹
                    have q17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7))) _ (HeckeWeil.Money.payLeaf 0 1 q16)
                    let q18 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0 * q6⁻¹))
                    let q19 := q18 + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)))
                    have q20 := HeckeWeil.Money.payRight _ _ _ q15 _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q17)
                    let q21 := q3 * ε
                    let q22 := HeckeWeil.Money.scale 1 (Real.log q21) + HeckeWeil.Money.scale 1 (Real.log q3)
                    let q23 := HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1) + q22
                    let q24 := Real.log (HeckeWeil.Money.NormLemma.qp 0 1 * q21)
                    let q25 := HeckeWeil.Money.scale 1 q24
                    let q26 := HeckeWeil.Money.scale 1 (Real.log ε) + q25
                    let q27 := HeckeWeil.Money.scale 1 (Real.log q7)
                    let q28 := HeckeWeil.Money.scale 1 (Real.log q6) + q27
                    let q29 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q28
                    let q30 := q23 + (q26 + q29)
                    have q31 := HeckeWeil.Money.payLeft _ _ _ q27 _ (HeckeWeil.Money.payLeaf 0 1 (Real.log q6))
                    have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ q31
                    have q33 := HeckeWeil.Money.payRight _ _ _ q23 _ (HeckeWeil.Money.payRight _ _ _ q26 _ q32)
                    let q34 := q15 + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7)) + HeckeWeil.Money.scale 0 q16 + q19)
                    have q35 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q34 _ q33)
                    have q36 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q30 _ q20) q35 (HeckeWeil.Money.weakenEq _ _ (Real.log_inv q6))
                    let q37 := HeckeWeil.Money.scale 0 (Real.log q6) + q27
                    let q38 := q26 + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q37)
                    have q39 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
                    have q40 := HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q39)
                    have q41 := HeckeWeil.Money.payLeaf 3 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                    have q42 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ q41
                    have q43 := HeckeWeil.Money.payLeft _ _ _ q38 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q42)
                    have q44 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q34 _ q43)
                    have q45 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q34 _ q40) q44
                    let q46 := HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q22
                    have q47 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))
                    have q48 := HeckeWeil.Money.payRight _ _ _ q26 _ (HeckeWeil.Money.payLeft _ _ _ q37 _ q47)
                    have q49 := HeckeWeil.Money.payLeft _ _ _ q34 _ (HeckeWeil.Money.payRight _ _ _ q46 _ q48)
                    have q50 := HeckeWeil.Money.payLe _ _ _ _ _ _ q45 q49 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 1))
                    have q51 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7))
                    have q52 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q16) _ q51
                    have q53 := HeckeWeil.Money.payRight _ _ _ q15 _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q52)
                    let q54 := q26 + (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q37)
                    let q55 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7)) + HeckeWeil.Money.scale 0 q16
                    have q56 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))
                    have q57 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q56
                    have q58 := HeckeWeil.Money.payRight _ _ _ q55 _ (HeckeWeil.Money.payRight _ _ _ q18 _ q57)
                    let q59 := HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1) + q22 + q54
                    have q60 := HeckeWeil.Money.payRight _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q58)
                    have q61 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 q46 _ q54 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q39))) (HeckeWeil.Money.payNeg _ _ _ _ q60)
                    have q62 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ (q46 + q54) _ q53) q61 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 7))
                    have q63 := HeckeWeil.Money.stepLL _ _ _ q36 (HeckeWeil.Money.stepLL _ _ _ q50 q62)
                    have q64 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                    have q65 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))) _ q64
                    have q66 := HeckeWeil.Money.payRight _ _ _ q55 _ (HeckeWeil.Money.payRight _ _ _ q18 _ q65)
                    have q67 := HeckeWeil.Money.payRight _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q66)
                    have q68 := HeckeWeil.Money.payLeaf 4 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                    have q69 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ q68
                    have q70 := HeckeWeil.Money.payLeft _ _ _ q54 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q69)
                    let q71 := q15 + (q55 + (q18 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)))))
                    let q72 := HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1) + q22 + q54 + q71
                    have q73 := HeckeWeil.Money.payScale 1 2 (q59 + q71) q72 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q71 _ q70)
                    have q74 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 2 1 (Real.log 1))
                    have q75 := HeckeWeil.Money.payLeft _ _ _ q54 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q74)
                    have q76 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q73 (HeckeWeil.Money.payLeft _ _ _ q71 _ q75)
                    have q77 := HeckeWeil.Money.payLe _ _ _ _ _ _ q67 q76 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                    have q78 := HeckeWeil.Money.payLeaf 3 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                    have q79 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ q78
                    have q80 := HeckeWeil.Money.payLeft _ _ _ q54 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q79)
                    let q81 := q23 + q54
                    have q82 := HeckeWeil.Money.payScale 1 3 (q81 + q71) q72 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q71 _ q80)
                    have q83 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q82 (HeckeWeil.Money.payLeft _ _ _ q71 _ q75)
                    have q84 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q56
                    have q85 := HeckeWeil.Money.payRight _ _ _ q55 _ (HeckeWeil.Money.payRight _ _ _ q18 _ q84)
                    have q86 := HeckeWeil.Money.payRight _ _ _ q81 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q85)
                    have q87 := HeckeWeil.Money.payLe _ _ _ _ _ _ q83 q86 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 7 1 3 0 rfl))
                    have q88 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0 * q6⁻¹))
                    have q89 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))) _ q88
                    have q90 := HeckeWeil.Money.payRight _ _ _ q15 _ (HeckeWeil.Money.payRight _ _ _ q55 _ q89)
                    have q91 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))) _ q64
                    have q92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0 * q6⁻¹))) _ q91
                    have q93 := HeckeWeil.Money.payRight _ _ _ q15 _ (HeckeWeil.Money.payRight _ _ _ q55 _ q92)
                    have q94 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7))) _ (HeckeWeil.Money.payLeaf 0 1 q16)
                    let q95 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0 * q6⁻¹)) + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + HeckeWeil.Money.scale 1 (Real.log
                      (HeckeWeil.Money.NormLemma.qp 7 0)))
                    have q96 := HeckeWeil.Money.payRight _ _ _ q15 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q94)
                    have q97 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q81 _ q93) (HeckeWeil.Money.payRight _ _ _ q81 _ q96)
                    have q98 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q6) (HeckeWeil.Money.DB.evenPos _ 2 hr)
                    have q99 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 3 0 (q6⁻¹)) q98
                    have q100 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q99)
                    have q101 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q81 _ q90) q97 q100
                    have q102 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7)) + HeckeWeil.Money.scale 1 q16 + q95) _ (@HeckeWeil.Money.payRight 1 _ _ q10 q14
                      (@HeckeWeil.Money.payRight 1 _ _ q12 q14 (@HeckeWeil.Money.payLeaf 0 1 q14)))
                    let q103 := q12 + HeckeWeil.Money.scale 0 q14
                    let q104 := q10 + q103
                    have q105 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q16) _ q51
                    have q106 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q105)
                    let q107 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 0 7)) + HeckeWeil.Money.scale 1 q16
                    let q108 := q107 + q95
                    have q109 := HeckeWeil.Money.payLeft _ _ _ q108 _ (@HeckeWeil.Money.payRight 1 q103 _ q10 _ (@HeckeWeil.Money.payLeft 1 q12 _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                    have q110 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q81 _ q106) (HeckeWeil.Money.payRight _ _ _ q81 _ q109)
                    have q111 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q3)
                    have q112 := HeckeWeil.Money.DB.mulNN _ _ q111 (HeckeWeil.Money.relax _ _ he)
                    have q113 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 0 1 q21) q112
                    have q114 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr r) (HeckeWeil.Money.NormLemma.qp_nat 1)
                    have q115 := HeckeWeil.Money.NormLemma.tr _ _ _ q114 (HeckeWeil.Money.NormLemma.rpnat r 1)
                    have q116 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN r 2) q115
                    have q117 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr ε) q116
                    have q118 := HeckeWeil.Money.NormLemma.tr _ _ _ q117 (HeckeWeil.Money.NormLemma.ticomm ε q6)
                    have q119 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 7)
                    have q120 := HeckeWeil.Money.NormLemma.tr _ _ _ q119 (HeckeWeil.Money.NormLemma.qp_inv 7 0)
                    have q121 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q118 q120
                    have q122 := HeckeWeil.Money.NormLemma.ticomm (q6 * ε) (HeckeWeil.Money.NormLemma.qp 0 7)
                    have q123 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv (ε * r ^ 2 :) 8) (HeckeWeil.Money.NormLemma.tr _ _ _ q121 q122)
                    have q124 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q123 (HeckeWeil.Money.NormLemma.rr q3)
                    have q125 := HeckeWeil.Money.NormLemma.tr _ _ _ q124 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ q3) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _)
                      (@HeckeWeil.Money.NormLemma.ticomm _ q3)))
                    have q126 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q125
                    have q127 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 0 7)
                    have q128 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q127 (@HeckeWeil.Money.NormLemma.tr _ _ q11 (@HeckeWeil.Money.NormLemma.tiass q3 _ q5) (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ q8
                      (HeckeWeil.Money.NormLemma.rr q3) (@HeckeWeil.Money.NormLemma.tiass q6 ε q5)))
                    have q129 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ q5) q128
                    have q130 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q5 _) q129
                    have q131 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
                    have q132 := HeckeWeil.Money.NormLemma.tr _ _ _ q131 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
                    have q133 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr ε) q132
                    have q134 := HeckeWeil.Money.NormLemma.ticomm ε (HeckeWeil.Money.NormLemma.qp 0 1)
                    have q135 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv ε 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q133 q134)
                    have q136 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q135 (HeckeWeil.Money.NormLemma.rr q3)
                    have q137 := HeckeWeil.Money.NormLemma.tr _ _ _ q136 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ ε q3) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q21 (@HeckeWeil.Money.NormLemma.rr _)
                      (@HeckeWeil.Money.NormLemma.ticomm ε q3)))
                    have q138 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q126 q130) q137
                    have q143 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log q21)) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q3))
                    have q144 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1)) _ q143
                    let q145 := q104 + q108
                    have q146 := HeckeWeil.Money.payLeft _ _ _ q145 _ (HeckeWeil.Money.payLeft _ _ _ q54 _ q144)
                    have q147 := HeckeWeil.Money.payLeft _ _ _ q108 _ (@HeckeWeil.Money.payLeft 1 q10 _ q103 _ (@HeckeWeil.Money.payRight 1 q9 _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                    let q148 := HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1) + (HeckeWeil.Money.scale 1 (Real.log q21) + HeckeWeil.Money.scale 2 (Real.log q3))
                    have q149 := HeckeWeil.Money.payRight _ _ _ (q148 + q54) _ q147
                    have q154 := fun (q150 : 0 < q13) => have q153 := (fun (q151 : q11 ≤ 0) => have q152 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 0 7 q11) q151 :); (HeckeWeil.Money.absurdLe _ _ q152 q150 :) :);
                      (HeckeWeil.Money.refuteLe _ _ q153 :)
                    have q158 := HeckeWeil.Money.payLeft _ _ _ q145 _ (@HeckeWeil.Money.payRight 1 q54 _ q148 _ (@HeckeWeil.Money.payRight 1 _ _ q26 _ (@HeckeWeil.Money.payRight 1 q37 q28 _ _ q31)))
                    have q159 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log q6)) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q7))
                    have q160 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1))) _ q159
                    have q161 := HeckeWeil.Money.payRight _ _ _ q148 _ (HeckeWeil.Money.payRight _ _ _ q26 _ q160)
                    have q162 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q158 (HeckeWeil.Money.payLeft _ _ _ q145 _ q161)
                    have q168 := fun (q163 : 0 < q11) (q164 : 0 ≤ q3) => have q167 := (fun (q165 : q8 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q164 q165) q163 :); (HeckeWeil.Money.refuteLe _ _ q167 :)
                    have q171 := HeckeWeil.Money.payLeft _ _ _ q25 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log ε))
                    let q172 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 0 1)) + q28
                    have q173 := HeckeWeil.Money.payRight _ _ _ q148 _ (HeckeWeil.Money.payLeft _ _ _ q172 _ q171)
                    have q174 := HeckeWeil.Money.payLeft _ _ _ q108 _ (@HeckeWeil.Money.payLeft 1 q10 _ q103 _ (@HeckeWeil.Money.payLeft 1 _ _ q9 _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                    have q175 := HeckeWeil.Money.payRight _ _ _ (q148 + (HeckeWeil.Money.scale 2 (Real.log ε) + q25 + q172)) _ q174
                    have q176 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q145 _ q173) q175
                    have q182 := fun (q177 : 0 < q8) (q178 : 0 ≤ q6) => have q181 := (fun (q179 : q7 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q178 q179) q177 :); (HeckeWeil.Money.refuteLe _ _ q181 :)
                    let q187 := q26 + q172
                    have q188 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log q3)) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q21))
                    have q189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 2 (Real.log 1)) _ q188
                    let q190 := HeckeWeil.Money.scale 2 (Real.log q5) + q9 + q103 + q108
                    have q191 := HeckeWeil.Money.payLeft _ _ _ q190 _ (HeckeWeil.Money.payLeft _ _ _ q187 _ q189)
                    have q197 := fun (q192 : 0 < q11) (q193 : 0 ≤ q8) => have q196 := (fun (q194 : q3 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q194 q193) q192 :); (HeckeWeil.Money.refuteLe _ _ q196 :)
                    have q198 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q5)
                    have q199 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.relax _ _ he) q198
                    have q200 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN r 1) q199
                    have q204 := HeckeWeil.Money.payLeft _ _ _ q190 _ (@HeckeWeil.Money.payRight 1 _ q187 q23 _ (@HeckeWeil.Money.payRight 1 q29 q172 q26 _ (@HeckeWeil.Money.payLeft 1 _ _ q28 _ q47)))
                    have q205 := HeckeWeil.Money.payRight _ _ _ q23 _ (@HeckeWeil.Money.payLeft 1 q26 _ q29 q24 (@HeckeWeil.Money.payRight 1 q25 _ _ q24 (@HeckeWeil.Money.payLeaf 1 1 q24)))
                    have q207 := HeckeWeil.Money.payRight _ _ _ (q23 + (HeckeWeil.Money.scale 1 (Real.log ε) + HeckeWeil.Money.scale 2 q24 + q29)) _ (@HeckeWeil.Money.payRight 1 q108 _ q104 _ (@HeckeWeil.Money.payRight 1 q95 q19 q107 _
                      (@HeckeWeil.Money.payLeft 1 _ q18 _ _ q88)))
                    have q213 := fun (q208 : 0 < q7) (q209 : 0 ≤ ε) => have q212 := (fun (q210 : q5 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q209 q210) q208 :); (HeckeWeil.Money.refuteLe _ _ q212 :)
                    have q215 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                    have q216 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q116)
                    have q217 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 4 (r ^ 2 :)) q216
                    have q218 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q217
                    have q221 := HeckeWeil.Money.payLeft _ _ _ (q107 + q19) _ (@HeckeWeil.Money.payRight 1 q103 _ q10 q14 (@HeckeWeil.Money.payRight 1 _ _ q12 q14 (@HeckeWeil.Money.payLeaf 0 1 q14)))
                    have q225 := fun (q1 : (¬Nat.cast (Fintype.card (Grid n)) * (ε * r ^ 2 / 8 * q3) ≤ ε / 2 * q3 :)) => have q139 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q138 q1) :);
                      have q140 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q113 q139) :); have q141 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q81 _ q102) q110
                      (HeckeWeil.Money.weakenEq _ _ q140) :); have q142 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q77 q87) (HeckeWeil.Money.stepLL _ _ _ q101 q141) :); have q155 := (HeckeWeil.Money.protectCut _ q154
                      (HeckeWeil.Money.stepLT _ _ _ q113 q139) :); have q156 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q155) :); have q157 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                      (HeckeWeil.Money.payRight _ _ _ q81 _ q109) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q146 q149) q156 :); have q169 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q168 q155 q111) :);
                      have q170 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q149 q162 (HeckeWeil.Money.weakenEq _ _ q169) :); have q183 := (HeckeWeil.Money.protectCut _ q182 (HeckeWeil.Money.protectCut _ q168 q155 q111)
                      (HeckeWeil.Money.DB.evenNN r 1) :); have q184 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q183) :); have q185 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                      (HeckeWeil.Money.payLeft _ _ _ q145 _ q161) q176 q184 :); have q186 := (HeckeWeil.Money.stepLL _ _ _ q157 (HeckeWeil.Money.stepLL _ _ _ q170 q185) :); have q201 := (HeckeWeil.Money.DB.mulPP _ _
                      (HeckeWeil.Money.protectCut _ q197 q155 q200) he :); have q202 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q201) :); have q203 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                      (@HeckeWeil.Money.payPlus 1 _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 q23 q148 _ _ q144)) (@HeckeWeil.Money.payLeft 1 _ _ _ _ q173)) q191 q202 :);
                      have q206 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q204 q191) (HeckeWeil.Money.payLeft _ _ _ q190 _ q205) (@HeckeWeil.Money.flipEq q24 _ (@HeckeWeil.Money.DB.mulLogP _ q21
                      (@HeckeWeil.Money.DB.Same.pos q21 _ (HeckeWeil.Money.DB.scaleSame 0 1 q21) q201))) :); have q214 := (HeckeWeil.Money.protectCut _ q213 q183 (HeckeWeil.Money.relax _ _ he) :);
                      have q219 := (HeckeWeil.Money.DB.logPosLe _ _ q214 (HeckeWeil.Money.Translate.yes _ _ q218 hn) :); have q220 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 q145 q190 _ _ q174) q207 q219 :);
                      have q222 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q30 _ _ q24 q205) (HeckeWeil.Money.payRight _ _ _ q30 _ q221) (@HeckeWeil.Money.DB.logPosLt _ q13 (@HeckeWeil.Money.DB.Same.pos q21 _
                      (HeckeWeil.Money.DB.scaleSame 0 1 q21) q201) q139) :); have q223 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q203 q206) (HeckeWeil.Money.stepLT _ _ _ q220 q222) :);
                      have q224 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q63 q142) (HeckeWeil.Money.stepLT _ _ _ q186 q223) :); (HeckeWeil.Money.crash _ q224 :)
                    exact byContradiction q225))
    have hF := rank_same_rows F T s (fun i hi j => if_neg hi)
    apply (Nat.cast_le.mpr hF).trans
    rw [Nat.cast_add]
    linarith
  · intro i j
    change ‖O i j - if i ∈ s then O i j else T i j‖ ≤ _
    split
    · simp [(Real.exp_pos _).le]
    · exact h _ i (by assumption) rfl j

end OAI.NumberTheory.ShaFiniteness.Jets
