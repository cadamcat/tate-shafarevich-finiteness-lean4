-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Ram.Enlarge
import OAI.NumberTheory.ShaAV.Seed.Auxiliary.Pads
import OAI.NumberTheory.HeckeWeil.Money
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Choosing the coefficient field

We enlarge the base to a field with enough residue representatives
at every prime where we request control of the different. Also
account for the cost of later approximations to local sections.
-/

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits Real Filter

namespace SAV.Auxiliary

attribute [local instance] pads

theorem prepField (F : Amb) [NumberField F] (S : Finset Nat.Primes) (a r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Nat.Primes) (m : ℕ), p.val ≤ m →
      ∃ (V : Amb) (_ : NumberField V), F ≤ V ∧
        adelicCost V ≤ C * (1 + log m)^2 ∧
        (∑ q ∈ insert p S, (r : ℝ) * log q.val) ≤ C * (1 + log m)^2 ∧
        ∀ q ∈ insert p S, ResidueWide V q (m^a) ∧ ∀ e : Pad q, localDiff V e ≤ C := by
  obtain ⟨E,hE,enlarge⟩ := enlargeResidue F S
  obtain ⟨D,hD⟩ := fixed_localDiff_bound F
  let s := ∑ q ∈ S, (r : ℝ) * log q.val
  obtain ⟨B,hB,hE',hD',ha,hr,hs⟩ :=
    ((eventually_ge_atTop (100 : ℝ)).and
      ((eventually_ge_atTop E).and ((eventually_ge_atTop D).and
        ((eventually_ge_atTop (a : ℝ)).and ((eventually_ge_atTop (r : ℝ)).and
          (eventually_ge_atTop s)))))).exists
  refine ⟨B^10, by (set_option backward.isDefEq.respectTransparency false in
                    have q2 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log B)
                    have q3 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log (B ^ 10)) :) _ q2
                    have q4 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q3
                    have q5 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log 1))) _ q4
                    let q6 := OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log (B ^ 10)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log B) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
                    have q7 := OAI.NumberTheory.HeckeWeil.Money.payScale 4096000 10 (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log 1)) + (OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log (B ^ 10)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                      (log B) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) :) (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log 1)) + q6) (log B) q5
                    have q8 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4096000 4096000 (log (B ^ 10) :)
                    have q9 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)) _ q8
                    have q10 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
                      (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q9
                    have q11 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 4096000 (log 1))) _ q10
                    have q12 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 10)
                    have q13 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q7 q11 q12
                    let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 8192000 (log (B ^ 10)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)
                    have q15 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4096000 (log 1)
                    have q16 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q15
                    have q17 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1) _ q16
                    have q18 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q14 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q17
                    have q19 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ log_one
                    have q20 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q18 (@OAI.NumberTheory.HeckeWeil.Money.payZero 4096000 _) q19
                    have q21 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q13 q20
                    let q22 := q14 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
                    have q23 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1886323240000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                    have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q23
                    have q25 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1) _ q24
                    have q26 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q25
                    have q27 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886323240000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + q22)
                      (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                      (log 1)) + q22) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q26
                    have q28 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
                    have q29 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q28
                    have q30 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q14 _ q29
                    have q31 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q30
                    have q32 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q27 q31
                    have q33 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
                    have q34 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q33
                    have q35 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q14 _ q34
                    have q36 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886323240000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q35
                    have q37 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q32 q36 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
                    let q38 := q14 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
                    let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886323240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                      (log 1)) + q38
                    have q40 := OAI.NumberTheory.HeckeWeil.Money.payScale 188640516 6931 q39 (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886323240000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + q38) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1307467416396 _ _ _ _
                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1307467416396 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1307467416396 _)))
                    have q41 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1886323240000 1886405160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                    have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q41
                    have q43 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q42
                    have q44 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q43
                    let q45 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 3772728400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                      (log 1)) + q38
                    have q46 := OAI.NumberTheory.HeckeWeil.Money.payScale 188640516 10000 q39 q45 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q44
                    have q47 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q40 q46 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
                    have q48 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q37 q47
                    have q49 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q21 q48
                    have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1886595370000 1886133030000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                    have q51 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q50
                    have q52 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q51
                    have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q52
                    let q54 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886595370000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                      (log 1)) + q38
                    have q55 := OAI.NumberTheory.HeckeWeil.Money.payScale 188613303 10000 q54 q45 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q53
                    let q56 := OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886595370000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + q38
                    have q57 := OAI.NumberTheory.HeckeWeil.Money.payScale 188613303 6932 q54 q56 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1307467416396 _ _ q38 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1307467416396 _ _ _ _
                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1307467416396 _)))
                    have q58 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q55 q57 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                    have q59 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1886405160000 190210000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                    have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q59
                    have q61 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1) _ q60
                    have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q38 _ q61
                    let q63 := OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + q38
                    have q64 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 19021 q63 q56 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q62
                    have q65 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 4096 q63 (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) + (q14 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q38 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q14 _
                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ q28)))
                    have q66 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                    have q67 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q64 q65 q66
                    have q68 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q58 q67
                    have q69 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
                    have q70 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
                    have q71 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q70 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
                    have q72 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q71 hB
                    have q73 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q69 q72
                    have q74 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q33
                    have q75 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q14 _ q74
                    have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q75
                    have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8192000 (log (B ^ 10)) :) _ q2
                    have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
                      (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q77
                    have q79 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1307467416396 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1886405160000 (log
                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1))) _ q78
                    have q80 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q76 q79 q73
                    have q81 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q69 q72
                    have q82 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 10 q81
                    have q83 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 10
                    have q84 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
                    have q85 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q84
                    have q86 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 9
                    have q87 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q85 q86
                    have q88 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q83 q87
                    have q89 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q88
                    have q97 := fun (q1 : (¬1 ≤ B ^ 10 :)) => have q90 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q89 q1 :); have q91 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q90 :);
                      have q92 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q82 q91 :); have q93 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4096000 q6 _ _ _
                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 _ _ _ _ q8))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4096000 _ _ q6 _ q17) q92 :);
                      have q94 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q80 q93 :); have q95 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q68 q94 :); have q96 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q49 q95 :);
                      (OAI.NumberTheory.HeckeWeil.Money.crash _ q96 :)
                    exact Classical.byContradiction q97), fun p m hm => ?_⟩
  have hp := p.property.two_le
  obtain ⟨V,hV,hFV,_,hcost,hwide⟩ := enlarge (m^a) (pow_pos (by omega) _) p
  refine ⟨V,hV,hFV,?_,?_,?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := adelicCost ↥V
     let q3 := log (Nat.cast m)
     let q4 := 1 + q3
     let q5 := q4 ^ 2
     let q6 := log q5
     let q7 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q6
     let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log q3) + q7
     let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12637048600000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q8
     let q10 := q5 * B ^ 10
     let q11 := log q10
     let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q11
     let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 409600000 (log B) + q12
     let q14 := log q4
     have q15 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 81920000 q14
     let q16 := log (B ^ 10)
     let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q16
     have q18 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q15
     have q19 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q13 _ q18
     have q20 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q9 _ q19
     let q21 := Nat.cast a * q3
     let q22 := log q21
     let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q22 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (Nat.cast a))
     let q24 := 1 + q21
     let q25 := q24 ^ 2
     let q26 := log q25
     let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q26
     let q28 := log q24
     let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q28
     let q30 := q27 + q29
     let q31 := q23 + q30
     let q32 := q25 * E
     let q33 := log q32
     let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q33
     let q35 := q34 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log E)
     let q36 := q35 + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     let q37 := q31 + q36
     have q38 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q37 _ q20
     let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q14
     let q40 := q39 + q17
     let q41 := q40 + q13
     let q42 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q14
     let q43 := q42 + q17
     have q44 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (q9 + q41 + q37) (q9 + (q43 + q13) + q37) q14 q38
     have q45 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q6
     have q46 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log q3)) _ q45
     have q47 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12637048600000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q46
     have q48 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q47
     have q49 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q37 _ q48
     have q50 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q44 q49 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q6 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q4 2))
     let q51 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q6
     let q52 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log q3) + q51
     let q53 := OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12637048600000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q52
     have q54 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q53 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 409600000 _ q13 q40 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600000 _ _ q12 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 409600000 _)))
     have q55 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q37 _ q54
     let q56 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B) + q12
     let q57 := q40 + q56
     have q58 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 10 (q53 + q57 + q37) (q53 + q41 + q37) (log B) q55
     have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q53 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q40 _ q56 q16 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q17 _ q39 q16
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q16)))
     have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q37 _ q59
     have q61 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 10)
     have q62 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q58 q60 q61
     have q63 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q50 q62
     have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q36 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q30 q23 q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q27 q29 q26
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q26)))
     let q65 := q39 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q16 + q56
     let q66 := q53 + q65
     have q67 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q64
     have q68 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 81920000 q28
     let q69 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q26
     have q70 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q69 _ q68
     have q71 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q70
     have q72 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q36 _ q71
     have q73 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q72
     let q74 := q69 + q29
     let q75 := OAI.NumberTheory.HeckeWeil.Money.scale 163840000 q28
     let q76 := q69 + q75
     let q77 := q23 + q76
     have q78 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (q66 + (q23 + q74 + q36)) (q66 + (q77 + q36)) q28 q73
     have q79 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q67 q78 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q26 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q24 2))
     have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12636475160000 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1) _ q80
     have q82 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q52 _ q81
     have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q65 _ q82
     let q84 := q77 + (q35 + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q84 _ q83
     let q86 := OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636475160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q52
     let q87 := q86 + q65
     have q88 := OAI.NumberTheory.HeckeWeil.Money.payScale 286720000 2 (q87 + q84) (q66 + q84) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q85
     have q89 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q90 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q89
     have q91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q90
     have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q77 _ q91
     have q93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q92
     have q94 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q88 q93
     have q95 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 286720000 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q95
     have q97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q96
     have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q77 _ q97
     have q99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q87 _ q98
     have q100 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q94 q99 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
     have q101 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q79 q100
     have q102 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q63 q101
     have q103 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q33
     have q104 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log E)) _ q103
     have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q104
     have q106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q77 _ q105
     have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q87 _ q106
     let q108 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q33
     let q109 := q108 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log E)
     have q110 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q109 + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q76 _ q23 q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q69 q27 q75 q26
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q26)))
     have q111 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q87 _ q110
     let q112 := q27 + q75
     let q113 := q23 + q112
     have q114 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log E)
     have q115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q108 _ q114
     have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q115
     have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q113 _ q116
     have q118 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q87 _ q117
     have q119 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q111 q118
     have q120 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q4 1) (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN B 5)
     have q121 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 10
     have q122 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
     have q123 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q122
     have q124 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 9
     have q125 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q123 q124
     have q126 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q121 q125
     have q127 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q4 2
     have q128 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q127 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q4 1))
     have q129 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q126 q128
     have q130 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (B ^ 10 :) q5
     have q131 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q129 q130
     have q132 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q131
     have q136 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q25
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q24 q24 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q24) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q24 1))
     have q137 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr E) q136
     have q138 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm E q25
     have q139 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q137 q138
     have q140 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q139
     have q141 := @congrArg _ Prop _ _ (fun _a => q2 ≤ E * (1 + log _a) ^ 2 :) (@Nat.cast_pow ℝ semiring m a)
     have q142 := @congrArg _ Prop _ _ (fun _a => q2 ≤ E * (1 + _a) ^ 2 :) (log_pow (Nat.cast m) a)
     have q143 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q140 (Eq.mp q142 (Eq.mp q141 hcost))
     have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q40 _ q56 q16 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q17 _ q39 q16
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q16)))
     let q149 := q108 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log E)
     let q150 := q149 + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     let q151 := q113 + q150
     have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q151 _ q148
     have q153 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q86 q57 q6
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q8 q52 _ q6 q46))) q152
     let q154 := OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636475160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q8
     have q155 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q56 _ q40 q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q12 _ _ q11
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q11)))
     have q156 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q151 _ q155
     have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6931 1 1
     let q164 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3
     have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q164 _ q163
     have q166 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1))) _ q165
     have q167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q3)
     have q168 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1))) _ q167
     have q169 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q166 q168
     let q171 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q164
     have q172 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log 1)
     have q173 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q172
     let q174 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q4
     have q175 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _ q173
     have q176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q171 _ q175
     let q178 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q164
     let q179 := q174 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1))
     let q180 := q178 + q179
     have q181 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q180 (q171 + q179) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q171 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q164 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
     have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q183 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1)) _ q182
     have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _ q183
     have q185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q178 _ q184
     have q186 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q180 (q178 + (q174 + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2
       (log 1)))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q185
     let q190 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q164
     have q191 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q180 (q190 + q179) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q178 _ q179 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q164 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6932 _)))
     have q193 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)) _
       (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)
     have q194 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q3) _ q193
     have q195 := OAI.NumberTheory.HeckeWeil.Money.payZero 1
       (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q3 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1))))
     have q202 := fun (q157 : q4 = q4) (q158 : log 1 = 0) (q159 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       (q160 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q161 : log 1 ≤ q3) =>
       have q170 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q169 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)))
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q157) :); have q177 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q176 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q158) :);
       have q187 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q181 q186 q159 :); have q188 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q177 q187 :); have q189 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q170 q188 :);
       have q192 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q186 q191 q160 :); have q200 := (fun (q162 : q4 ≤ 0) => have q196 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q194 q195 q162 :);
       have q197 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q179 q190 _ q175)
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q190 _ _ q3 q167) q161) q196 :); have q198 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q192 q197 :); have q199 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q189 q198 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q199 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q200 :)
     have q203 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Nat.cast m)
     have q204 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast m)
     have q205 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ q204
     have q206 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
     have q207 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
     let q208 : ℝ := Nat.cast p.val
     have q209 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q208
     have q210 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q207 q209
     have q211 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q210 hp
     have q212 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q206 q211
     have q213 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q209 q204
     have q214 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q213 hm
     have q215 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q212 q214
     have q216 := OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q205 q215
     have q217 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q203 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q216
     have q218 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q202 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) log_one OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q217
     have q219 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q218
     have q220 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
     have q221 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
     have q222 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q221 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
     have q223 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q222 hB
     have q224 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q220 q223
     have q225 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 10 q224
     have q226 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q219 q225
     have q227 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q226
     have q228 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q153 q156 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q227)
     have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q150 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 _ q23 q112 q22 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 _ _ _ q22
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 81920000 q22)))
     let q231 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q11
     let q232 := q40 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B) + q231)
     let q233 := q154 + q232
     have q234 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q233 _ q230
     have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 81920000 (log (Nat.cast a))
     have q236 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q22) _ q235
     have q237 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q112 _ q236
     have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q150 _ q237
     have q239 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q233 _ q238
     have q240 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 81920000 (log q3)
     have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q7 _ q240
     have q242 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636475160000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q241
     have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q232 _ q242
     let q244 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q22 + OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log (Nat.cast a)) + q112
     let q245 := q244 + q150
     have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q245 _ q243
     have q247 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q239 q246
     have q253 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6933 1 1
     have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q21) _ q253
     let q255 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q24
     let q256 := q255 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q257 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q256 _ q254
     have q258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6934 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q21)
     have q259 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q256 _ q258
     have q260 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q257 q259
     let q263 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q21
     let q264 := OAI.NumberTheory.HeckeWeil.Money.scale 3 1 + q263
     let q265 := q264 + q256
     have q266 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q265 (OAI.NumberTheory.HeckeWeil.Money.scale 6934 1 + q263 + q256) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q256 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 6931 _)))
     let q269 := OAI.NumberTheory.HeckeWeil.Money.scale 6935 1 + q263 + q256
     have q270 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q265 q269 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q264 _ q256 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q263 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 6932 _)))
     have q272 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 6933 1 + q263 + q256) q269 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q256 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q263 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6933 2 _)))
     have q279 := fun (q248 : q24 = q24) (q249 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       (q250 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q251 : OAI.NumberTheory.HeckeWeil.Money.scale 2 1 < q24) =>
       have q261 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q248 :); have q262 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q24
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q24))) q260 q261 :); have q267 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q266
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q265 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q256 _ q264 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q255 _ q182))) q249 :);
       have q268 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q262 q267 :); have q271 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q265 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q256 _ q264 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q255 _ q182))) q270 q250 :); have q273 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q272
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q256 _ _ q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q255 _ _ q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q24))) q251 :); have q277 := (fun (q252 : q21 ≤ 0) =>
       have q274 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q273 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q21 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q21 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q263 _ q21
       (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q21))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q252) :); have q275 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q271 q274 :);
       have q276 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q268 q275 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q276 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q277 :)
     have q280 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q24
     have q287 := fun (q281 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 < q28) (q282 : 0 < q24) => have q285 := (fun
       (q283 : q24 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 1) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q24 q28 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q24) _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) 1) q282 q283) q281 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q285 :)
     let q302 := q12 + q30
     let q303 := q35 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     let q304 := q302 + q303
     have q305 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q7 _ q15
     let q306 := q17 + OAI.NumberTheory.HeckeWeil.Money.scale 409600000 (log B)
     have q307 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q306 _ q305
     have q308 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ q307
     have q309 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q304 _ q308
     let q310 := q7 + q39
     let q311 := q7 + q42
     have q312 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) + (q310 + q306) + q304)
       (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
       (log 1)) + (q311 + q306) + q304) q14 q309
     have q313 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q310 _ q306 q6
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q7 q51 q39 q6 q45))
     have q314 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q304 _ q313
     have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 409600000 (log B)
     have q317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q17 _ q316
     let q318 := q51 + q39
     have q319 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q318 _ q317
     have q320 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ q319
     have q321 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q304 _ q320
     let q322 := q17 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)
     have q323 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 10 (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) + (q318 + q322) + q304)
       (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
       (log 1)) + (q318 + q306) + q304) (log B) q321
     have q324 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q322 _ q318 q16
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q17 _ _ q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q16)))
     have q325 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q304 _ q324
     have q327 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q26
     have q328 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q327
     have q329 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q12 _ q328
     have q330 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q303 _ q329
     let q331 := q318 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q16 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B))
     let q332 := OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
       (log 1)) + q331
     have q333 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q332 _ q330
     let q334 := q12 + q76
     have q335 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (q332 + (q12 + q74 + q303)) (q332 + (q334 + q303)) q28 (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 _ _ q332 q28
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 _ _ q303 q28 (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 q74 q76 q12 q28 q70)))
     have q339 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15841334120000 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q340 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) _ q339
     have q341 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1) _ q340
     have q342 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q331 _ q341
     let q343 := q334 + (q35 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     have q344 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q343 _ q342
     let q345 := OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15841334120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
       (log 1)) + q331
     have q346 := OAI.NumberTheory.HeckeWeil.Money.payScale 368640000 2 (q345 + q343) (q332 + q343) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q344
     have q347 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q348 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q347
     have q349 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q348
     have q350 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q334 _ q349
     have q351 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q332 _ q350
     have q352 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q346 q351
     have q353 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q354 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q353
     have q355 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q354
     have q356 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q334 _ q355
     have q357 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q345 _ q356
     have q359 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q75 _ q327
     have q360 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q12 _ q359
     have q361 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q109 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q360
     have q362 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q345 _ q361
     have q363 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q362 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q345 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q109 q149 _ _ q115)))
     let q366 := q12 + q112
     let q367 := q149 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     let q368 := q366 + q367
     have q369 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q39 _ q45
     have q370 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q322 _ q369
     have q371 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15841334120000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ q370
     have q372 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q368 _ q371
     have q373 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15841334120000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q322 _ q318 q16
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q17 _ _ q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q16)))
     have q374 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q368 _ q373
     have q375 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q372 q374
     let q376 := q310 + q322
     let q377 := OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15841334120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
       (log 1)) + q376
     have q378 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q377 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q366 _ q367 q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q12 q231 q112 q11
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q11)))
     let q380 := q231 + q112
     let q381 := q380 + q367
     have q382 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10980026129836 1
     have q383 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 15841334120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
       (log 1)) _ q382
     have q384 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q383
     have q385 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q381 _ q384
     let q386 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15841334120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
       (log 1)) + q376 + q381
     have q387 := OAI.NumberTheory.HeckeWeil.Money.payScale 1584190756 6931 q386 (q377 + q381) 1 q385
     have q388 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15841334120000 15841907560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q389 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) _ q388
     have q390 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q389
     have q391 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q390
     have q392 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q381 _ q391
     let q393 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 31683241680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
       (log 1)) + q376 + q381
     have q394 := OAI.NumberTheory.HeckeWeil.Money.payScale 1584190756 10000 q386 q393 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q392
     have q399 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15843619450000 15839622230000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q400 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) _ q399
     have q401 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q400
     have q402 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q401
     have q403 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q381 _ q402
     let q404 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15843619450000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
       (log 1)) + q376 + q381
     have q405 := OAI.NumberTheory.HeckeWeil.Money.payScale 1583962223 10000 q404 q393 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q403
     let q406 := OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15843619450000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
       (log 1)) + q376 + q381
     have q407 := OAI.NumberTheory.HeckeWeil.Money.payScale 1583962223 6932 q404 q406 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10980026129836 _ _ q381 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10980026129836 _ _ q376 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10980026129836 _ _ _ _ q382)))
     have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15841907560000 1711890000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q410 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) _ q409
     have q411 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1) _ q410
     have q412 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q411
     have q413 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q381 _ q412
     let q414 := OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15841907560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
       (log 1)) + q376
     let q415 := q414 + q381
     have q416 := OAI.NumberTheory.HeckeWeil.Money.payScale 90000 19021 q415 q406 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q413
     have q417 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q414 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 q367 _ q380 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q149 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ _ _ q347)))
     have q418 := OAI.NumberTheory.HeckeWeil.Money.payScale 90000 4096 q415 (q414 + (q380 + (q149 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q417
     have q420 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q353
     have q421 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q149 _ q420
     have q422 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q380 _ q421
     have q423 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q414 _ q422
     have q424 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15841907560000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 q322 _ q310 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q17 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 _)))
     have q425 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q380 + (q149 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) _ q424
     let q429 := q17 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log B)
     let q430 := q310 + q429
     let q431 := OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15841907560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
       (log 1)) + q430
     have q432 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q11
     have q433 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q112 _ q432
     have q434 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q149 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q433
     have q435 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q431 _ q434
     have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log E)) _ q103
     have q437 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q436
     have q438 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q366 _ q437
     have q439 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q431 _ q438
     have q441 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q27 _ q68
     have q442 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q12 _ q441
     let q443 := q34 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log E)
     let q444 := q443 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     have q445 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q444 _ q442
     have q446 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q431 _ q445
     have q447 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15841907560000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q448 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) _ q447
     have q449 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1) _ q448
     have q450 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q430 _ q449
     let q451 := q302 + q444
     have q452 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q451 _ q450
     let q453 := OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15841989480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
       (log 1)) + q430 + q451
     have q454 := OAI.NumberTheory.HeckeWeil.Money.payScale 81920000 1 (q431 + q451) q453 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q452
     have q455 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 81920000 (log 1)
     have q456 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 15841989480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q455
     have q457 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1) _ q456
     have q458 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q430 _ q457
     have q459 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q451 _ q458
     have q460 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q454 q459
     have q463 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15841989480000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q464 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) _ q463
     have q465 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1) _ q464
     have q466 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q430 _ q465
     have q467 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q451 _ q466
     have q468 := OAI.NumberTheory.HeckeWeil.Money.payScale 81920000 1 q453 (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) + q430 + q451) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q467
     have q469 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q468 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 _ _ q451 q14 (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 q430 _ _ q14
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 q310 q311 q429 q14 q305)))
     have q471 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ q114
     have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q471
     have q473 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q302 _ q472
     have q474 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) + (q311 + q429)) _ q473
     have q475 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 40960000 (log B)
     have q476 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q17 _ q475
     have q477 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q311 _ q476
     have q478 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10980026129836 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 15842071400000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ q477
     have q479 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q304 _ q478
     have q487 := fun (q288 : log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q14) (q289 : q11 ≤ q33) (q290 : q11 = q6 + q16) (q291 : q33 = q26 + log E) (q292 : log E ≤ log B)
       (q293 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ log B) (q294 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q295 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) (q296 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
       (q297 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q298 : q26 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q28)
       (q299 : q16 = OAI.NumberTheory.HeckeWeil.Money.scale 10 (log B)) (q300 : q6 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q14) => have q315 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q312 q314
       (@OAI.NumberTheory.HeckeWeil.Money.flipEq q6 _ q300) :); have q326 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q323 q325 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q299) :);
       have q336 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q333 q335 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q26 _ q298) :); have q337 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q326 q336 :);
       have q338 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q315 q337 :); have q358 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q352 q357 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q295) :);
       have q364 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q345 q33 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q334 q33
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q109 q35 _ q33 q104))) q363 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q33 _ q291) :); have q365 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q358 q364 :);
       have q379 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q375 q378 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q11 _ q290) :); have q395 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q387 q394 q297 :);
       have q396 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q379 q395 :); have q397 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q365 q396 :); have q398 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q338 q397 :);
       have q408 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q405 q407 q296 :); have q419 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q416 q418 q294 :);
       have q426 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q423 q425 q293 :); have q427 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q419 q426 :); have q428 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q408 q427 :);
       have q440 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q435 q439 q289 :); have q470 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q459 q469 q288 :);
       have q480 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q474 q479 q292 :); have q481 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q470 q480 :); have q485 := (fun (q301 : q28 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) => have q461 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q446 q460 q301 :); have q462 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q440 q461 :);
       have q482 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q462 q481 :); have q483 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q428 q482 :); have q484 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q398 q483 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q484 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q485 :)
     have q493 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 82700692 10000 1
     have q494 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q164 _ q493
     have q495 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q494
     have q496 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q3
     have q497 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 82710692 1) _ q496
     have q498 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q497
     have q499 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q495 q498
     let q501 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q4
     let q502 := q501 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q503 := q178 + q502
     have q504 := OAI.NumberTheory.HeckeWeil.Money.payScale 11932 6931 q503 (OAI.NumberTheory.HeckeWeil.Money.scale 82700692 1 + q164 + q502) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82700692 q178 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82700692 _ _ q164 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 82700692 _)))
     let q505 := q178 + (q501 + OAI.NumberTheory.HeckeWeil.Money.scale 238640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q506 := OAI.NumberTheory.HeckeWeil.Money.payScale 11932 10000 q503 q505 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 119320000 q502 _ q178 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 119320000 _ _ q501 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 119320000 119320000 _)))
     let q509 := q501 + OAI.NumberTheory.HeckeWeil.Money.scale 119330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q510 := q178 + q509
     have q511 := OAI.NumberTheory.HeckeWeil.Money.payScale 11931 10000 q510 q505 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 119310000 _ _ q178 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 119310000 _ _ q501 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 119330000 119310000 _)))
     have q512 := OAI.NumberTheory.HeckeWeil.Money.payScale 11931 6932 q510 (OAI.NumberTheory.HeckeWeil.Money.scale 82705692 1 + q164 + q509) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82705692 q178 _ q509 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82705692 _ _ q164 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 82705692 _)))
     have q514 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 119320000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q515 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q501 _ q514
     have q516 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 82705692 1 + q164) _ q515
     have q517 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 82705692 1) _ q496
     have q518 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q502 _ q517
     let q520 := OAI.NumberTheory.HeckeWeil.Money.scale 82705692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q3
     have q521 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 (q520 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
       (q520 + q502) q4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q502 _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q501 _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q4)))
     have q528 := fun (q488 : q4 = q4) (q489 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       (q490 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q491 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q3) =>
       have q500 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q499 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ q4
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q4))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q488) :); have q507 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q504 q506 q489 :);
       have q508 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q500 q507 :); have q513 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q511 q512 q490 :);
       have q519 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q516 q518 q491 :); have q526 := (fun (q492 : q174 < 1) => have q522 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q521
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q520 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 82705692 5000 _))) q492 :);
       have q523 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q519 q522 :); have q524 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q513 q523 :); have q525 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q508 q524 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q525 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q526 :)
     have q529 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
     have q533 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
     have q534 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q208) _ q533
     have q535 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast m)) _ q534
     have q536 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q208
     have q537 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) _ q536
     have q538 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast m)) _ q537
     have q544 := fun (q530 : OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ≤ q208) (q531 : q208 ≤ Nat.cast m) => have q539 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q535 q538 q530 :); have q542 := (fun
       (q532 : Nat.cast m < OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) => have q540 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q208 _ q538
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)) q531) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)) q535 q532) :); have q541 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q539 q540 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q541 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q542 :)
     have q545 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q544 q211 q214
     have q546 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q529 _ _ _ q203 q206 q545
     have q547 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q528 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q546
     have q548 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ q174 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q4 q14
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) 1) OAI.NumberTheory.HeckeWeil.Money.DB.onePos q547
     have q549 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q10
     have q550 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q32
     have q554 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q32) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q10)
     have q555 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2) _ q554
     have q556 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q10 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q32) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2)
     have q564 := fun (q551 : q10 < q2) (q552 : q2 ≤ q32) => have q557 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q555 q556 q551 :); have q558 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q556
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q32 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q32))) q552 :); have q562 := (fun (q553 : q32 < q10) =>
       have q559 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q32 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q32
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q32))) q555 q553 :); have q560 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q558 q559 :); have q561 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q557 q560 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q561 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q562 :)
     have q567 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hE
     have q568 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q567 hE'
     have q569 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q220 q223
     have q570 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have q571 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl
     have q573 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast a)
     have q574 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q573
     have q582 := fun (q575 : log 1 = 0) (q576 : log 1 < q3) => have q580 := (fun (q577 : q3 ≤ 0) => have q578 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q3
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ q172) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) q576) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q3 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q577) :); have q579 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ q172) (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q575)) q578 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q579 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q580 :)
     let q589 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast m)
     let q590 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q208 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q591 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q590
     let q592 := q589 + q591
     have q593 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 q592 (OAI.NumberTheory.HeckeWeil.Money.scale 6933 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast m) + q591) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6931 2 _)))
     have q594 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q592 (q589 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q590)) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q591 _ q589 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q590 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
     let q600 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (Nat.cast m)
     let q601 := q600 + q591
     have q602 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q601 (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (Nat.cast m) + q591) 1
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q591 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
     have q603 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q601 (q600 + (OAI.NumberTheory.HeckeWeil.Money.scale 1
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q208 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q591 _ q600 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q590 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ q182)))
     have q605 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q601 (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (Nat.cast m) + q591) 1
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q600 _ q591 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6932 _)))
     have q613 := fun (q583 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 1) (q584 : OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ≤ q208)
       (q585 : q208 ≤ Nat.cast m) (q586 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       (q587 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
       have q595 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q593 q594 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q583) :); have q596 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q591 _ q589 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q590 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q591 _ q589 q208
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q590 _ _ q208 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q208 q536))) q584 :); have q597 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q591 _ q589 q208 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q590 _ _ q208 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q208 q536)))
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q589 _ q591 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q585 :);
       have q598 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q596 q597 :); have q599 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q595 q598 :); have q604 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q602 q603 q586 :);
       have q606 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q603 q605 q587 :); have q611 := (fun (q588 : @LE.le ℝ _ (Nat.cast m) 1) => have q607 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q591 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q591 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6932 1 _))) q588 :); have q608 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q606 q607 :);
       have q609 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q604 q608 :); have q610 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q599 q609 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q610 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q611 :)
     have q614 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q613 (OAI.NumberTheory.HeckeWeil.Money.DB.qVal 1 0) q211 q214 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q615 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q203 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q614
     have q616 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q582 log_one q615
     have q617 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q574 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q616)
     have q618 := OAI.NumberTheory.HeckeWeil.Money.DB.addPN _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q617
     have q624 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8758681605908 1
     have q625 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12636475160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q624
     let q626 := OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log q3) + q7
     have q627 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q626 _ q625
     have q628 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q232 _ q627
     have q629 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q245 _ q628
     let q630 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636475160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q626 + q232 + q245
     have q631 := OAI.NumberTheory.HeckeWeil.Money.payScale 1263696668 6931 q630 (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636475160000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q626 + q232 + q245) 1 q629
     have q632 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12636475160000 12636966680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q633 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q632
     have q634 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q626 _ q633
     have q635 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q232 _ q634
     have q636 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q245 _ q635
     let q637 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 25273441840000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q626 + q232 + q245
     have q638 := OAI.NumberTheory.HeckeWeil.Money.payScale 1263696668 10000 q630 q637 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q636
     have q639 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q631 q638 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
     have q643 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12638298150000 12635143690000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q644 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q643
     have q645 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q626 _ q644
     have q646 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q232 _ q645
     have q647 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q245 _ q646
     let q648 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12638298150000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q626 + q232 + q245
     have q649 := OAI.NumberTheory.HeckeWeil.Money.payScale 1263514369 10000 q648 q637 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q647
     have q650 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12638298150000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q624
     have q651 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q626 _ q650
     have q652 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q232 _ q651
     have q653 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q245 _ q652
     let q654 := OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12638298150000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q626 + q232 + q245
     have q655 := OAI.NumberTheory.HeckeWeil.Money.payScale 1263514369 6932 q648 q654 1 q653
     have q656 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q649 q655 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q657 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12636966680000 1331470000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q658 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1) _ q657
     have q659 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q626 _ q658
     have q660 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q232 _ q659
     have q661 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q245 _ q660
     let q662 := OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636966680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q626
     let q663 := q662 + q232
     let q664 := q663 + q245
     have q665 := OAI.NumberTheory.HeckeWeil.Money.payScale 70000 19021 q664 q654 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q661
     have q666 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q663 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 q150 _ q244 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 _ _ q149 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 286720000 _ _ _ _ q89)))
     have q667 := OAI.NumberTheory.HeckeWeil.Money.payScale 70000 4096 q664 (q663 + (q244 + (q149 + (OAI.NumberTheory.HeckeWeil.Money.scale 573440000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q666
     have q668 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q665 q667 q570
     have q669 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q656 q668
     have q670 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q95
     have q671 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q149 _ q670
     have q672 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q244 _ q671
     have q673 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q663 _ q672
     have q674 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 286720000 (log B)
     have q675 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q231 _ q674
     have q676 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q40 _ q675
     have q677 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q662 _ q676
     let q678 := q244 + (q149 + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
     have q679 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q678 _ q677
     have q680 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q673 q679 q569
     let q685 := q174 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q686 := q178 + q685
     have q687 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q686 (q171 + q685) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q178 q171 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q164 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
     have q690 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6932 1
     have q691 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q164 _ q690
     have q692 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q685 _ q691
     have q693 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q686 (q190 + q685) 1 q692
     have q699 := fun (q681 : q4 = q4) (q682 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       (q683 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q688 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q687
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q686 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q685 _ q178 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q174 _ q182))) q682 :);
       have q689 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q4 q4 (@OAI.NumberTheory.HeckeWeil.Money.payPlus 1 _ _ _ _ q3
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q171 q190 _ _ q165) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q190 _ _ q3 q167)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q171 q4
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q174 _ q4 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4))) (@OAI.NumberTheory.HeckeWeil.Money.flipEq q4 q4 q681)) q688 :);
       have q694 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q686 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q685 _ q178 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q174 _ q182))) q693 q683 :); have q697 := (fun (q684 : q4 ≤ q3) => have q695 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q694
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q4 q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q685 q190 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q174 _ q4 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)))
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q190 _ _ q3 q167) q684) :); have q696 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q689 q695 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q696 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q697 :)
     have q700 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q699 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q701 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) q616 q700
     have q702 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636966680000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q241
     have q703 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q40 + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log B) + q231)) _ q702
     have q704 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q678 _ q703
     let q705 := OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1 + OAI.NumberTheory.HeckeWeil.Money.scale 12636966680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q8
     have q706 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log B) + q231) _ q18
     have q707 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q705 _ q706
     have q708 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q678 _ q707
     have q709 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q704 q708 q701
     have q710 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q680 q709
     have q711 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q669 q710
     have q712 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log B)) _ q432
     have q713 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ q712
     have q714 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q705 _ q713
     have q715 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q678 _ q714
     have q717 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 286720000 81920000 (log B)
     have q718 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q12 _ q717
     have q719 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ q718
     have q720 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q705 _ q719
     let q721 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q22 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (Nat.cast a))
     let q722 := q443 + (OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 286720000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     have q723 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q721 + q112 + q722) _ q720
     have q731 := fun (q724 : 0 < q21) (q725 : 0 ≤ q3) => have q729 := (fun (q726 : @LE.le ℝ _ (Nat.cast a) 0) => have q727 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q726 q725 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q727 q724 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q729 :)
     let q736 := q43 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log B) + q12)
     have q737 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12636966680000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q738 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 8758681605908 1) _ q737
     have q739 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q8 _ q738
     have q740 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q736 _ q739
     let q741 := q721 + q30 + q722
     have q742 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q741 _ q740
     let q743 := q705 + q736
     let q744 := q9 + q736
     have q745 := OAI.NumberTheory.HeckeWeil.Money.payScale 81920000 1 (q743 + q741) (q744 + q741) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q742
     have q746 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 81920000 q22
     have q747 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (Nat.cast a))) _ q746
     have q748 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q30 _ q747
     have q749 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q722 _ q748
     have q750 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q744 _ q749
     have q751 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q745 q750
     have q752 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q24
     have q756 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q263 + q255) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 1)
     have q757 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q255 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q21)
     have q758 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 1) _ q757
     have q759 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q756 q758
     have q762 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q21 + q255))
       (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q21 + q255)) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 1))
     have q763 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q21) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q24)
     have q764 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ q763
     let q766 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q24
     have q767 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + (q263 + q766)) (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q21 + q766)) q21
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q263 _ _ q21 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q21)))
     have q768 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q766 _ q263 q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q24))
     have q774 := fun (q753 : q24 = q24) (q754 : OAI.NumberTheory.HeckeWeil.Money.scale 2 1 < q24) => have q760 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q753 :); have q761 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q24 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q255 _ q263 q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q24))) q759 q760 :);
       have q765 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q762 q764 q754 :); have q772 := (fun (q755 : q263 < q24) => have q769 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q767 q768 q755 :);
       have q770 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q765 q769 :); have q771 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q761 q770 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q771 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q772 :)
     have q778 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q37 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q736 _ q9 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q13 q43 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q12 _ q475)))
     have q779 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q37 _ q744 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q36 q722 q31 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q35 q443 _ _ q471))) q778 q568
     have q784 := fun (q1 : (¬q2 ≤ B ^ 10 * q4 ^ 2 :)) => have q133 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q132 q1 :); have q134 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q133 :);
       have q135 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q120 q134 :); have q144 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q135 q143 :); have q145 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q144 :);
       have q146 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q145 :); have q147 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q107 q119 q146 :); have q229 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q147 q228 :);
       have q565 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q564 q134 q143 :); have q566 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q549 _ _ _ q550 q226 q565 :);
       have q572 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q487 q548 q566 q227 q145 q568 q569 q570 q571 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
       (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q24 2) (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 10) (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q4 2) :); have q619 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q287 q572 q618 :);
       have q620 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q279 q280 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q619 :);
       have q621 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q620 :); have q622 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q621 :); have q623 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q234 q247 q622 :);
       have q640 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q623 q639 :); have q641 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q229 q640 :); have q642 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q102 q641 :);
       have q716 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q715 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q678 _ _ q33 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q244 q33
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q149 q443 _ q33 q436))) q566 :); have q732 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q731 q620 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q616) :);
       have q733 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q732 ha :); have q734 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 _ q244 _ _ q237)) q723 q733 :); have q735 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q716 q734 :);
       have q775 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q774 q280 q619 :); have q776 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q752 _ q263 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q21 q22
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q21) 1) q618 q775 :); have q777 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 _ _ _ q28
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 _ _ q722 q28 (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 q30 q112 q721 q28 q441))) q751 q776 :); have q780 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q777 q779 :);
       have q781 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q735 q780 :); have q782 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q711 q781 :); have q783 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q642 q782 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q783 :)
     exact Classical.byContradiction q784)
  · have hs' : ∑ q ∈ S, (r : ℝ) * log q.val ≤ B := hs
    by_cases hpS : p ∈ S
    · (set_option backward.isDefEq.respectTransparency false in
       let q1 := log (Nat.cast m)
       let q2 := 1 + q1
       have q3 := @congrArg _ Prop _ _ ((fun _a => ∑ q ∈ _a, Nat.cast r * log (Nat.cast q.val) ≤ B ^ 10 * q2 ^ 2 : (Finset Nat.Primes → Prop)) :) (Finset.insert_eq_of_mem hpS)
       let q5 := ∑ q ∈ S, Nat.cast r * log (Nat.cast q.val)
       let q6 := log q2
       have q7 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3276800 q6
       let q8 := q2 ^ 2
       let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 1638400 (log q8)
       have q10 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q9 _ q7
       have q11 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3276800 (log 1)) _ q10
       have q12 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 454944657548 1 + OAI.NumberTheory.HeckeWeil.Money.scale 656394356800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q11
       let q13 := q8 * B ^ 10
       let q14 := log q13
       let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 1638400 q14
       let q16 := q15 + (OAI.NumberTheory.HeckeWeil.Money.scale 14745600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 14745600 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
       let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 1638400 (log (B ^ 10)) + OAI.NumberTheory.HeckeWeil.Money.scale 16384000 (log B) + q16
       have q18 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q12
       let q19 := q9 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q6
       let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 3276800 (log 1) + q19
       let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 454944657548 1 + OAI.NumberTheory.HeckeWeil.Money.scale 656394356800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q20 + q17
       have q22 := OAI.NumberTheory.HeckeWeil.Money.payScale 1638400 2 q21 (OAI.NumberTheory.HeckeWeil.Money.scale 454944657548 1 + OAI.NumberTheory.HeckeWeil.Money.scale 656394356800 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 3276800 (log 1) + (q9 + OAI.NumberTheory.HeckeWeil.Money.scale 3276800 q6)) + q17) q6 q18
       have q23 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1638400 1638400 (log q8)
       have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q6) _ q23
       have q25 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3276800 (log 1)) _ q24
       have q26 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 454944657548 1 + OAI.NumberTheory.HeckeWeil.Money.scale 656394356800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q25
       have q27 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q26
       have q28 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q22 q27 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q2 2))
       let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 3276800 (log q8) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q6
       let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 454944657548 1 + OAI.NumberTheory.HeckeWeil.Money.scale 656394356800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 3276800
         (log 1) + q29)
       have q31 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 16384000 (log B)
       have q32 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1638400 (log (B ^ 10)) :) _ q31
       have q33 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q32
       have q34 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q30 _ q33
       let q35 := OAI.NumberTheory.HeckeWeil.Money.scale 1638400 (log (B ^ 10)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)
       have q36 := OAI.NumberTheory.HeckeWeil.Money.payScale 1638400 10 (q30 + (q35 + q16)) (q30 + q17) (log B) q34
       have q37 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q30 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1638400 q35 _ q16 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1638400 _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1638400 1638400 _)))
       have q38 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 10)
       have q39 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q36 q37 q38
       have q40 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q28 q39
       let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 3276800 (log (B ^ 10)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)
       have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3276800 3276800 (log 1)
       have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q42
       have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 454944657548 1 + OAI.NumberTheory.HeckeWeil.Money.scale 656394356800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q43
       have q45 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q41 + q16) _ q44
       have q46 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
       have q47 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 3276800 _) q45 q46
       let q48 := q41 + (q15 + (OAI.NumberTheory.HeckeWeil.Money.scale 14745600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
       have q49 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 656364865600 29491200 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q50 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 454944657548 1) _ q49
       let q51 := OAI.NumberTheory.HeckeWeil.Money.scale 6553600 (log 1) + q29
       have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q51 _ q50
       have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q48 _ q52
       let q54 := OAI.NumberTheory.HeckeWeil.Money.scale 454944657548 1 + OAI.NumberTheory.HeckeWeil.Money.scale 656364865600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q51
       let q55 := OAI.NumberTheory.HeckeWeil.Money.scale 454944657548 1 + OAI.NumberTheory.HeckeWeil.Money.scale 656394356800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q51
       have q56 := OAI.NumberTheory.HeckeWeil.Money.payScale 14745600 2 (q54 + q48) (q55 + q48) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q53
       have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 14745600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
       have q58 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 14745600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q57
       have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q15 _ q58
       have q60 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _ q59
       have q61 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q55 _ q60
       have q62 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q56 q61
       have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 14745600 14745600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
       have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q63
       have q65 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q15 _ q64
       have q66 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _ q65
       have q67 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q54 _ q66
       have q68 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q62 q67 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
       have q69 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1638400 1638400 (log (B ^ 10) :)
       have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)) _ q69
       have q71 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q15 + (OAI.NumberTheory.HeckeWeil.Money.scale 29491200 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q70
       have q72 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q54 _ q71
       have q73 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1638400 _ q54 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1638400 _ q51 _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 1638400 q19 q29 _ _ q24))) q72
       let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 6553600 (log 1) + q19
       let q75 := OAI.NumberTheory.HeckeWeil.Money.scale 454944657548 1 + OAI.NumberTheory.HeckeWeil.Money.scale 656364865600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q74
       have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1638400 1638400 q14
       have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 29491200 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q76
       have q78 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q77
       have q79 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q75 _ q78
       have q86 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6931 1 1
       let q87 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q1
       have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q87 _ q86
       have q89 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1))) _ q88
       have q90 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q1)
       have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1))) _ q90
       have q92 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q89 q91
       let q94 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q87
       have q95 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log 1)
       have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q95
       let q97 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q2
       have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q97 _ q96
       have q99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q94 _ q98
       let q101 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q87
       let q102 := q97 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1))
       let q103 := q101 + q102
       have q104 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q103 (q94 + q102) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q94 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q87 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
       have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q106 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1)) _ q105
       have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q97 _ q106
       have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q101 _ q107
       have q109 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q103 (q101 + (q97 + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 2
         (log 1)))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q108
       let q113 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q87
       have q114 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q103 (q113 + q102) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q101 _ q102 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q87 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6932 _)))
       have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)) _
         (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2)
       have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q1) _ q116
       have q118 := OAI.NumberTheory.HeckeWeil.Money.payZero 1
         (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1))))
       have q125 := fun (q80 : q2 = q2) (q81 : log 1 = 0) (q82 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
         (q83 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q84 : log 1 ≤ q1) =>
         have q93 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q92 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2)))
         (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q80) :); have q100 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q99 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q81) :);
         have q110 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q104 q109 q82 :); have q111 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q100 q110 :); have q112 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q93 q111 :);
         have q115 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q109 q114 q83 :); have q123 := (fun (q85 : q2 ≤ 0) => have q119 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q117 q118 q85 :);
         have q120 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ q1 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q102 q113 _ q98)
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q113 _ _ q1 q90) q84) q119 :); have q121 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q115 q120 :); have q122 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q112 q121 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q122 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q123 :)
       have q126 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Nat.cast m)
       have q127 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast m)
       have q128 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ q127
       have q129 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
       have q130 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
       have q131 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast p.val)
       have q132 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q130 q131
       have q133 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q132 hp
       have q134 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q129 q133
       have q135 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q131 q127
       have q136 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q135 hm
       have q137 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q134 q136
       have q138 := OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q128 q137
       have q139 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q126 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q138
       have q140 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q125 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) log_one OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q139
       have q141 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q140
       have q142 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
       have q143 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
       have q144 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q143 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
       have q145 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q144 hB
       have q146 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q142 q145
       have q147 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 10 q146
       have q148 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q141 q147
       have q149 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q148
       have q150 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q73 q79 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q149)
       have q151 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q68 q150
       have q152 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q47 q151
       have q153 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q40 q152
       let q154 := OAI.NumberTheory.HeckeWeil.Money.scale 3276800 q14
       let q155 := q35 + (q154 + (OAI.NumberTheory.HeckeWeil.Money.scale 29491200 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
       have q156 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 454944657548 1
       have q157 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 656364865600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q156
       have q158 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ q157
       have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q155 _ q158
       let q160 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 656364865600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q74 + q155
       have q161 := OAI.NumberTheory.HeckeWeil.Money.payScale 65639108 6931 q160 (q75 + q155) 1 q159
       have q162 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 656364865600 656391080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q163 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q162
       have q164 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ q163
       have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q155 _ q164
       let q166 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1312755945600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q74 + q155
       have q167 := OAI.NumberTheory.HeckeWeil.Money.payScale 65639108 10000 q160 q166 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q165
       have q168 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q161 q167 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
       have q169 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 656459555600 656296390000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q169
       have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ q170
       have q172 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q155 _ q171
       let q173 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 656459555600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q74 + q155
       have q174 := OAI.NumberTheory.HeckeWeil.Money.payScale 65629639 10000 q173 q166 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q172
       let q175 := OAI.NumberTheory.HeckeWeil.Money.scale 454944657548 1 + OAI.NumberTheory.HeckeWeil.Money.scale 656459555600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q74 + q155
       have q176 := OAI.NumberTheory.HeckeWeil.Money.payScale 65629639 6932 q173 q175 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 454944657548 _ _ q155 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 454944657548 _ _ q74 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 454944657548 _ _ _ _ q156)))
       have q177 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q174 q176 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
       have q178 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 656391080000 68475600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 454944657548 1) _ q178
       have q180 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ q179
       have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q155 _ q180
       let q182 := OAI.NumberTheory.HeckeWeil.Money.scale 454944657548 1 + OAI.NumberTheory.HeckeWeil.Money.scale 656391080000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q74
       let q183 := q182 + q155
       have q184 := OAI.NumberTheory.HeckeWeil.Money.payScale 3600 19021 q183 q175 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q181
       have q185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 29491200 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q57
       have q186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ q185
       have q187 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q186
       have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q182 _ q187
       have q189 := OAI.NumberTheory.HeckeWeil.Money.payScale 3600 4096 q183 (q182 + (q35 + (q154 + (OAI.NumberTheory.HeckeWeil.Money.scale 29491200 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 14745600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q188
       have q190 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
       have q191 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q184 q189 q190
       have q192 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q177 q191
       have q193 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q168 q192
       have q194 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 14745600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q63
       have q195 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q154 _ q194
       have q196 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q195
       have q197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q182 _ q196
       have q198 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 14745600 (log B)
       have q199 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1638400 (log (B ^ 10)) :) _ q198
       have q200 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q154 + (OAI.NumberTheory.HeckeWeil.Money.scale 14745600 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 14745600 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q199
       have q201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q182 _ q200
       have q202 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q142 q145
       have q203 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q197 q201 q202
       have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 14745600 1638400 (log B)
       have q205 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1638400 (log (B ^ 10)) :) _ q204
       have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q205
       have q207 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q182 _ q206
       have q208 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q13
       have q212 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 B) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q13)
       have q213 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q5) _ q212
       have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 B + OAI.NumberTheory.HeckeWeil.Money.scale 0 q13) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)
       have q222 := fun (q209 : q13 < q5) (q210 : q5 ≤ B) => have q215 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q213 q214 q209 :); have q216 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q214
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ B (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ B (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 B))) q210 :); have q220 := (fun (q211 : B < q13) =>
         have q217 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ B (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ B
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 B))) q213 q211 :); have q218 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q216 q217 :); have q219 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q215 q218 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q219 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q220 :)
       have q223 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 10
       have q224 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
       have q225 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q224
       have q226 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 9
       have q227 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q225 q226
       have q228 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q223 q227
       have q229 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q228 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q2 _)
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q130) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q2 1)))
       have q230 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (B ^ 10 :) q8
       have q231 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q229 q230
       have q232 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) q231
       have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 656391080000 3276800 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q239 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 454944657548 1) _ q238
       have q240 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q20 _ q239
       have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q240
       have q242 := OAI.NumberTheory.HeckeWeil.Money.payScale 3276800 1 (OAI.NumberTheory.HeckeWeil.Money.scale 454944657548 1 + OAI.NumberTheory.HeckeWeil.Money.scale 656391080000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q20 + q17) q21 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q241
       have q243 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q242 q18
       have q249 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 82700692 10000 1
       have q250 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q87 _ q249
       have q251 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q250
       have q252 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q1
       have q253 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 82710692 1) _ q252
       have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q253
       have q255 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q251 q254
       let q257 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q2
       let q258 := q257 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       let q259 := q101 + q258
       have q260 := OAI.NumberTheory.HeckeWeil.Money.payScale 11932 6931 q259 (OAI.NumberTheory.HeckeWeil.Money.scale 82700692 1 + q87 + q258) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82700692 q101 _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82700692 _ _ q87 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 82700692 _)))
       let q261 := q101 + (q257 + OAI.NumberTheory.HeckeWeil.Money.scale 238640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       have q262 := OAI.NumberTheory.HeckeWeil.Money.payScale 11932 10000 q259 q261 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 119320000 q258 _ q101 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 119320000 _ _ q257 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 119320000 119320000 _)))
       let q265 := q257 + OAI.NumberTheory.HeckeWeil.Money.scale 119330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       let q266 := q101 + q265
       have q267 := OAI.NumberTheory.HeckeWeil.Money.payScale 11931 10000 q266 q261 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 119310000 _ _ q101 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 119310000 _ _ q257 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 119330000 119310000 _)))
       have q268 := OAI.NumberTheory.HeckeWeil.Money.payScale 11931 6932 q266 (OAI.NumberTheory.HeckeWeil.Money.scale 82705692 1 + q87 + q265) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82705692 q101 _ q265 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82705692 _ _ q87 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 82705692 _)))
       have q270 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 119320000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q271 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q257 _ q270
       have q272 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 82705692 1 + q87) _ q271
       have q273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 82705692 1) _ q252
       have q274 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ q273
       let q276 := OAI.NumberTheory.HeckeWeil.Money.scale 82705692 1 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q1
       have q277 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 (q276 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
         (q276 + q258) q2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q258 _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q257 _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q2)))
       have q284 := fun (q244 : q2 = q2) (q245 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
         (q246 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q247 : log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q1) => have q256 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q255 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ q2
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q2))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q244) :);
         have q263 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q260 q262 q245 :); have q264 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q256 q263 :);
         have q269 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q267 q268 q246 :); have q275 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q272 q274 q247 :); have q282 := (fun (q248 : q97 < 1) =>
         have q278 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q277 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q276 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 82705692 5000 _))) q248 :); have q279 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q275 q278 :); have q280 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q269 q279 :);
         have q281 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q264 q280 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q281 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q282 :)
       have q285 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
       have q289 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
       have q290 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast p.val)) _ q289
       have q291 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast m)) _ q290
       have q292 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Nat.cast p.val)
       have q293 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) _ q292
       have q294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast m)) _ q293
       have q300 := fun (q286 : OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ≤ Nat.cast p.val) (q287 : LE.le (α := ℝ) (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p))) (Nat.cast m)) =>
         have q295 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q291 q294 q286 :); have q298 := (fun (q288 : Nat.cast m < OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) =>
         have q296 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ _ q294 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)) q287)
         (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)) q291 q288) :);
         have q297 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q295 q296 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q297 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q298 :)
       have q301 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q300 q133 q136
       have q302 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q285 _ _ _ q126 q129 q301
       have q303 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q284 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q302
       have q304 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ q97 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q2 q6
         (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) 1) OAI.NumberTheory.HeckeWeil.Money.DB.onePos q303
       have q305 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3276800 _ q182 q17 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3276800 q20 q74 _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3276800 _ _ q19 _ q42))) q243 q304
       have q310 := fun (q4 : (¬q5 ≤ B ^ 10 * q2 ^ 2 :)) => have q233 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q232 q4 :); have q234 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q233 :);
         have q235 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q222 q234 hs' :); have q236 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q208 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right B) q148 q235 :);
         have q237 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1638400 _ _ q182 q14 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1638400 q16 _ _ q14
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1638400 q15 q154 _ q14 q76))) q207 q236 :); have q306 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q237 q305 :);
         have q307 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q203 q306 :); have q308 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q193 q307 :); have q309 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q153 q308 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q309 :)
       exact Eq.mpr (id q3) (Classical.byContradiction q310))
    · (set_option backward.isDefEq.respectTransparency false in
       let q1 := log (Nat.cast m)
       let q2 := 1 + q1
       have q3 := @Finset.sum_insert _ ℝ _ _ instAddCommMonoid (fun q => Nat.cast r * log (Nat.cast q.val)) _ hpS
       have q4 := @congrArg _ Prop _ _ (fun _a => _a ≤ B ^ 10 * q2 ^ 2 :) q3
       let q6 := log (Nat.cast p.val)
       let q7 := ∑ x ∈ S, Nat.cast r * log (Nat.cast x.val)
       let q8 := q2 ^ 2
       let q9 := log q8
       let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q9
       let q11 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q1) + q10
       let q12 := log q2
       have q13 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 81920000 q12
       let q14 := log (B ^ 10)
       let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q14
       have q16 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q13
       have q17 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q11 _ q16
       have q18 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693752680000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1))) _ q17
       let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 409600000 (log B)
       let q20 := q8 * B ^ 10
       let q21 := log q20
       let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q21
       let q23 := log q6
       let q24 := q22 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q23
       let q25 := q6 * Nat.cast r
       let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q25) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (Nat.cast r))
       let q27 := q26 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
       let q28 := q19 + q24 + q27
       have q29 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q28 _ q18
       let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q12
       let q31 := q30 + q15
       let q32 := q11 + q31
       let q33 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q12
       let q34 := q33 + q15
       have q35 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 (OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693752680000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) + q32 + q28)
         (OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693752680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
         (log 1)) + (q11 + q34) + q28) q12 q29
       have q36 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693752680000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q11 _ q31 q9
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q10 _ _ q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q9)))
       have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q28 _ q36
       have q38 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q35 q37 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q9 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.powLog q2 2))
       let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q9
       let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q1) + q39
       let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693752680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
         (log 1)) + (q40 + q31)
       have q42 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600000 _ _ q27 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600000 _ q19 q24 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 409600000 _)))
       let q43 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)
       let q44 := q43 + q24
       let q45 := q44 + q27
       have q46 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 10 (q41 + q45) (q41 + q28) (log B) q42
       have q47 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693752680000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q31 _ q40 q14
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q15 _ q30 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q14)))
       have q48 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q47
       have q49 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 10)
       have q50 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q46 q48 q49
       let q51 := q40 + (q30 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q14)
       have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log 1)
       have q53 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 16693752680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q52
       have q54 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1) _ q53
       have q55 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q51 _ q54
       have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q55
       have q57 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
       have q58 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 40960000 _) q56 q57
       have q59 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q50 q58
       have q60 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q38 q59
       have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16693015400000 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) _ q61
       have q63 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1) _ q62
       have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q51 _ q63
       let q65 := q44 + (q26 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
       have q66 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q65 _ q64
       let q67 := OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693015400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
         (log 1)) + q51
       let q68 := OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693752680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
         (log 1)) + q51
       have q69 := OAI.NumberTheory.HeckeWeil.Money.payScale 368640000 2 (q67 + q65) (q68 + q65) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q66
       have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
       have q71 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q70
       have q72 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q26 _ q71
       have q73 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q72
       have q74 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ q73
       have q75 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q69 q74
       have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
       have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q76
       have q78 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q26 _ q77
       have q79 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q78
       have q80 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q67 _ q79
       have q81 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q75 q80 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
       have q82 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q9
       have q83 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log q1)) _ q82
       have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q31 _ q83
       have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693015400000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ q84
       let q86 := q26 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
       let q87 := q44 + q86
       have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q87 _ q85
       have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693015400000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q31 _ q40 q14
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q15 _ q30 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q14)))
       have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q87 _ q89
       have q91 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q88 q90
       have q92 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q86 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q24 _ q43 q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q22 _ _ q21
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q21)))
       let q93 := OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693015400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
         (log 1)) + q32
       have q94 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q93 _ q92
       have q101 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 117355692 10000 1
       let q102 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q6
       have q103 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ q101
       let q104 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q1
       have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q104 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q103
       let q106 := OAI.NumberTheory.HeckeWeil.Money.scale 117365692 1 + q102
       have q107 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q1
       have q108 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q107
       have q109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q106 _ q108
       have q110 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q105 q109
       let q111 := OAI.NumberTheory.HeckeWeil.Money.scale 117355692 1 + q102
       have q112 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q2
       have q113 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q112
       have q114 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q113
       have q115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ q114
       let q117 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q102
       let q118 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q2
       let q119 := q104 + (q118 + OAI.NumberTheory.HeckeWeil.Money.scale 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       let q120 := q117 + q119
       have q121 := OAI.NumberTheory.HeckeWeil.Money.payScale 16932 6931 q120 (q111 + q119) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117355692 _ q111 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 117355692 _ _ q102 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 117355692 _)))
       have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 169320000 169320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q123 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ q122
       have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q123
       have q125 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q117 _ q124
       let q126 := q117 + (q104 + (q118 + OAI.NumberTheory.HeckeWeil.Money.scale 338640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
       have q127 := OAI.NumberTheory.HeckeWeil.Money.payScale 16932 10000 q120 q126 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q125
       have q129 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 169330000 169310000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q130 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ q129
       have q131 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q130
       have q132 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q117 _ q131
       let q133 := q104 + (q118 + OAI.NumberTheory.HeckeWeil.Money.scale 169330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       let q134 := q117 + q133
       have q135 := OAI.NumberTheory.HeckeWeil.Money.payScale 16931 10000 q134 q126 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q132
       have q136 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 117365692 1
       have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ q136
       have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _ q137
       have q139 := OAI.NumberTheory.HeckeWeil.Money.payScale 16931 6932 q134 (q106 + q133) 1 q138
       have q143 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 169320000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q144 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ q143
       have q145 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q144
       have q146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q106 _ q145
       have q154 := fun (q95 : q2 = q2) (q96 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
         (q97 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q98 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q6)
         (q99 : q6 ≤ q1) => have q116 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q110 q115 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q95) :); have q128 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q121 q127 q96 :);
         have q140 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q135 q139 q97 :); have q141 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q128 q140 :); have q142 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q116 q141 :);
         have q147 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q146 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q106 _ q119 q6 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q102 _ _ q6
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q6))) q98 :); have q148 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q106 _ q119 q6
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q102 _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q6))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q119 _ q106 q1
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q104 _ _ q1 q107)) q99 :); have q152 := (fun (q100 : q2 ≤ 0) => have q149 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q148
         (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ q2 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q106 q2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ q2 q113))
         (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q100) :); have q150 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q147 q149 :); have q151 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q142 q150 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q151 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q152 :)
       have q155 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
       have q156 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
       have q157 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast p.val)
       have q158 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q156 q157
       have q159 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q158 hp
       have q160 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q155 q159
       have q161 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q155 q159
       have q162 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast m)
       have q163 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q157 q162
       have q164 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q163 hm
       have q165 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q161 q164
       have q166 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q154 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q160 q165
       have q167 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q166
       have q168 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
       have q169 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
       have q170 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q169 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
       have q171 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q170 hB
       have q172 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q168 q171
       have q173 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 10 q172
       have q174 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q167 q173
       have q175 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q174
       have q176 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q91 q94 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q175)
       have q177 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q81 q176
       let q178 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q21
       have q179 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log q25)
       have q180 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (Nat.cast r))) _ q179
       have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q180
       have q182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q43 + (q178 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q23)) _ q181
       have q183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q93 _ q182
       let q184 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q25)
       let q185 := q184 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log (Nat.cast r))
       have q186 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q185 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q43 q23 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q178 q23
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q23)))
       have q187 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q93 _ q186
       let q188 := q178 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q23
       let q189 := q43 + q188
       have q190 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log (Nat.cast r))
       have q191 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q184 _ q190
       have q192 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q191
       have q193 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q189 _ q192
       have q194 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q93 _ q193
       have q195 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q187 q194
       let q197 := q25 + q7
       let q206 := OAI.NumberTheory.HeckeWeil.Money.scale 2 B + OAI.NumberTheory.HeckeWeil.Money.scale 1 q20
       let q207 := q206 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q197
       have q209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q7) _ q208
       have q210 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 693200 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q25) _ q209
       have q211 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q207 _ q210
       have q212 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 693200 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q25)
       have q213 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q7 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q197) _ q212
       have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q207 _ q213
       let q215 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q25
       let q216 := OAI.NumberTheory.HeckeWeil.Money.scale 693200 1 + q215
       have q217 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q197) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q7)
       have q218 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ q217
       have q219 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q207 _ q218
       have q220 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q214 q219
       have q223 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 693100 100 1
       have q224 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q215 _ q223
       let q225 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q7
       let q226 := q225 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q197
       have q227 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q226 _ q224
       have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q207 _ q227
       let q229 := OAI.NumberTheory.HeckeWeil.Money.scale 693100 1 + q215
       let q230 := q229 + q226
       let q231 := q230 + q207
       have q232 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q231 (q216 + q226 + q207) 1 q228
       have q233 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)
       have q234 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q233
       have q235 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q206 _ q234
       have q236 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q230 _ q235
       have q237 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q231 (q230 + (q206 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1000000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) q236
       have q240 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 B) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q20)
       have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1000000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q240
       have q242 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q230 _ q241
       let q244 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q7 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q197
       let q245 := q229 + q244
       let q246 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q20
       have q247 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q246 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 B)
       have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1000000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q247
       have q249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q245 _ q248
       have q253 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q246 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 B)
       have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1000000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q253
       have q255 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q245 _ q254
       let q257 := OAI.NumberTheory.HeckeWeil.Money.scale 4 B + q246
       let q258 := q257 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       have q259 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 693100 _ q229 q244 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 693100 _ _ q215 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 693100 _)))
       let q260 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q215 + q244
       let q261 := q260 + q258
       have q262 := OAI.NumberTheory.HeckeWeil.Money.payScale 100 6931 q261 (q245 + q258) 1 q259
       have q263 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1000000 1000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q264 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) _ q263
       have q265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q257 _ q264
       have q266 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q260 _ q265
       have q267 := OAI.NumberTheory.HeckeWeil.Money.payScale 100 10000 q261 (q260 + (q257 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 2000000
         (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q266
       have q270 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 693200 _ q216 q244 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 693200 _ _ q215 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 693200 _)))
       let q271 := q216 + q244
       let q272 := q271 + q258
       have q273 := OAI.NumberTheory.HeckeWeil.Money.payScale 100 6932 q261 q272 1 q270
       have q275 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q246 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 B)
       have q276 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1000000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q275
       have q277 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q271 _ q276
       let q278 := OAI.NumberTheory.HeckeWeil.Money.scale 2 B + q246
       have q279 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q271 + (q278 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1000000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) q272 B q277
       have q287 := fun (q196 : q197 = q197) (q198 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 100 1) (q199 : q20 < q197) (q200 : q7 ≤ B)
         (q201 : OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 ≤ B) (q202 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
         (q203 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q204 : OAI.NumberTheory.HeckeWeil.Money.scale 2 B < q20) =>
         have q221 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q196 :); have q222 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q211 q220 q221 :); have q238 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q232 q237
         (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q198) :); have q239 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q222 q238 :); have q243 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q242
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q230 _ _ q197 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q226 _ q229 q197 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q225 q197 q208))) q199 :);
         have q250 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q7 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q229 q7
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q225 _ q7 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q7)))) q249 q200 :); have q251 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q243 q250 :);
         have q252 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q239 q251 :); have q256 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q245 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ q234)) q255 q201 :); have q268 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q262 q267 q202 :);
         have q269 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q256 q268 :); have q274 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q267 q273 q203 :); have q280 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q279
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q207 q271 q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q278 q206 _ q20 q240)) q204 :); have q285 := (fun (q205 : q25 ≤ 0) =>
         have q281 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q280 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q25 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q271 q207 q25
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q216 q244 q25 q212)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q205) :); have q282 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q274 q281 :);
         have q283 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q269 q282 :); have q284 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q252 q283 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q284 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q285 :)
       have q288 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q197
       have q289 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast r) q6
       have q290 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q289 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7)
       have q291 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 10
       have q292 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
       have q293 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q292
       have q294 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 9
       have q295 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q293 q294
       have q296 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q291 q295
       have q297 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q296 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q2 _)
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q156) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q2 1)))
       have q298 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (B ^ 10 :) q8
       have q299 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q297 q298
       have q300 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q290 q299
       have q309 := fun (q303 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log B < q21) (q304 : 0 < q20) => have q307 := (fun
         (q305 : q20 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 B) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q20 q21 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q20) _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ B _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right B) 1) q304 q305) q303 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q307 :)
       let q321 := q22 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
       let q322 := q15 + q19 + q321
       have q323 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q13
       have q324 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) _ q323
       have q325 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1 + OAI.NumberTheory.HeckeWeil.Money.scale 16125965160000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q324
       have q326 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q322 _ q325
       let q327 := q10 + q30
       let q328 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1) + q327
       let q329 := OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1 + OAI.NumberTheory.HeckeWeil.Money.scale 16125965160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q328 + q322
       have q330 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 2 q329 (OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1 + OAI.NumberTheory.HeckeWeil.Money.scale 16125965160000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1) + (q10 + q33)) + q322) q12 q326
       have q331 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q30 _ q82
       have q332 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) _ q331
       have q333 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1 + OAI.NumberTheory.HeckeWeil.Money.scale 16125965160000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q332
       have q334 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q322 _ q333
       let q336 := q39 + q30
       let q337 := OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1 + OAI.NumberTheory.HeckeWeil.Money.scale 16125965160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000
         (log 1) + q336)
       have q338 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q337 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600000 _ _ q321 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 409600000 q43 q19 q15 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 409600000 _)))
       let q339 := q15 + q43
       have q340 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 10 (q337 + (q339 + q321)) (q337 + q322) (log B) q338
       have q341 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q337 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q339 _ q321 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q15 _ q43 q14
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q14)))
       let q344 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q14 + q43
       have q345 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 81920000 81920000 (log 1)
       have q346 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q336 _ q345
       have q347 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1 + OAI.NumberTheory.HeckeWeil.Money.scale 16125965160000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q346
       have q348 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q344 + q321) _ q347
       let q350 := q344 + (q22 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
       have q351 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16125227880000 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q352 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1) _ q351
       let q353 := OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log 1) + q336
       have q354 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q353 _ q352
       have q355 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q350 _ q354
       let q356 := OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1 + OAI.NumberTheory.HeckeWeil.Money.scale 16125227880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q353
       let q357 := OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1 + OAI.NumberTheory.HeckeWeil.Money.scale 16125965160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q353
       have q358 := OAI.NumberTheory.HeckeWeil.Money.payScale 368640000 2 (q356 + q350) (q357 + q350) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q355
       have q359 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q358 (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 q350 _ q357 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ q321 q344 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q22 _ q71)))
       have q361 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q14
       have q362 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q361
       have q363 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q22 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q362
       have q364 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q356 _ q363
       have q365 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q356 _ q9 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q353 _ q9
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q327 q336 _ q9 q331))) q364
       let q366 := OAI.NumberTheory.HeckeWeil.Money.scale 163840000 (log 1) + q327
       let q367 := OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1 + OAI.NumberTheory.HeckeWeil.Money.scale 16125227880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q366
       have q368 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q21
       have q369 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q368
       have q370 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q339 _ q369
       have q371 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q367 _ q370
       let q376 := q339 + (q178 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
       have q377 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 11176821284268 1
       have q378 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 16125227880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q377
       have q379 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ q378
       have q380 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q379
       let q381 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 16125227880000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q366 + q376
       have q382 := OAI.NumberTheory.HeckeWeil.Money.payScale 1612584228 6931 q381 (q367 + q376) 1 q380
       have q383 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16125227880000 16125842280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q384 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q383
       have q385 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ q384
       have q386 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q385
       let q387 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 32251070160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q366 + q376
       have q388 := OAI.NumberTheory.HeckeWeil.Money.payScale 1612584228 10000 q381 q387 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q386
       have q390 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16127554170000 16123515990000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q391 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q390
       have q392 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ q391
       have q393 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q392
       let q394 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 16127554170000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q366 + q376
       have q395 := OAI.NumberTheory.HeckeWeil.Money.payScale 1612351599 10000 q394 q387 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q393
       let q396 := OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1 + OAI.NumberTheory.HeckeWeil.Money.scale 16127554170000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q366 + q376
       have q397 := OAI.NumberTheory.HeckeWeil.Money.payScale 1612351599 6932 q394 q396 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11176821284268 _ _ q376 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11176821284268 _ _ q366 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11176821284268 _ _ _ _ q377)))
       have q399 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16125842280000 1711890000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q400 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1) _ q399
       have q401 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ q400
       have q402 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q401
       let q403 := OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1 + OAI.NumberTheory.HeckeWeil.Money.scale 16125842280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q366
       let q404 := q403 + q376
       have q405 := OAI.NumberTheory.HeckeWeil.Money.payScale 90000 19021 q404 q396 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q402
       have q406 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q70
       have q407 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q178 _ q406
       have q408 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q339 _ q407
       have q409 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q403 _ q408
       have q410 := OAI.NumberTheory.HeckeWeil.Money.payScale 90000 4096 q404 (q403 + (q339 + (q178 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q409
       have q414 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q76
       have q415 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q178 _ q414
       have q416 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q339 _ q415
       have q417 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q403 _ q416
       have q418 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 (log B)
       have q419 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q15 _ q418
       have q420 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q178 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q419
       have q421 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q403 _ q420
       let q423 := q15 + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log B) + q321
       have q424 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16125842280000 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q425 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1) _ q424
       have q426 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ q425
       have q427 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q423 _ q426
       let q428 := OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1 + OAI.NumberTheory.HeckeWeil.Money.scale 16125883240000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q366
       have q429 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 1 (q403 + q423) (q428 + q423) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q427
       have q430 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q428 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q321 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q19 q15 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 40960000 _)))
       have q431 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q429 q430
       have q433 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16125883240000 81920000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q434 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1) _ q433
       have q435 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q328 _ q434
       have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q322 _ q435
       have q437 := OAI.NumberTheory.HeckeWeil.Money.payScale 81920000 1 (OAI.NumberTheory.HeckeWeil.Money.scale 11176821284268 1 + OAI.NumberTheory.HeckeWeil.Money.scale 16125883240000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q328 + q322) q329 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q436
       have q438 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q437 q326
       have q446 := fun (q310 : log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q12) (q311 : q21 = q9 + q14) (q312 : log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) ≤ log B) (q313 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q314 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) (q315 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
         (q316 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q317 : log 1 = 0)
         (q318 : q14 = OAI.NumberTheory.HeckeWeil.Money.scale 10 (log B)) (q319 : q9 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q12) => have q335 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q330 q334
         (@OAI.NumberTheory.HeckeWeil.Money.flipEq q9 _ q319) :); have q342 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q340 q341 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q318) :);
         have q343 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q335 q342 :); have q349 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 81920000 _) q348
         (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q317) :); have q360 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q359 (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 q350 _ q356 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q344 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q22 _ q77))) (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q314) :);
         have q372 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q365 q371 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q21 _ q311) :); have q373 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q360 q372 :);
         have q374 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q349 q373 :); have q375 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q343 q374 :); have q389 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q382 q388 q316 :);
         have q398 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q395 q397 q315 :); have q411 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q405 q410 q313 :);
         have q412 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q398 q411 :); have q413 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q389 q412 :); have q422 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q417 q421 q312 :);
         have q439 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 _ q428 q322 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 81920000 q328 q366 _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 81920000 _ _ q327 _ q345))) q438 q310 :); have q444 := (fun (q320 : q21 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log B) =>
         have q432 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q403 q21 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q321 _ _ q21
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q22 q178 _ q21 q368))) q431 q320 :); have q440 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q432 q439 :);
         have q441 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q422 q440 :); have q442 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q413 q441 :); have q443 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q375 q442 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q443 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q444 :)
       let q453 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q2
       have q454 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 82700692 10000 1
       have q455 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ q454
       have q456 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q104 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q455
       have q457 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q107
       have q458 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 82710692 1 + q102) _ q457
       have q459 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q456 q458
       let q461 := q118 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       let q462 := q104 + q461
       let q463 := q117 + q462
       let q464 := OAI.NumberTheory.HeckeWeil.Money.scale 82700692 1 + q102
       have q465 := OAI.NumberTheory.HeckeWeil.Money.payScale 11932 6931 q463 (q464 + q462) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82700692 q117 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82700692 _ _ q102 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 82700692 _)))
       have q466 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q117 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 119320000 q461 _ q104 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 119320000 _ _ q118 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 119320000 119320000 _)))
       let q467 := q117 + (q104 + (q118 + OAI.NumberTheory.HeckeWeil.Money.scale 238640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
       have q468 := OAI.NumberTheory.HeckeWeil.Money.payScale 11932 10000 q463 q467 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q466
       have q470 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 119330000 119310000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q471 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ q470
       have q472 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q471
       have q473 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q117 _ q472
       let q474 := q104 + (q118 + OAI.NumberTheory.HeckeWeil.Money.scale 119330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       let q475 := q117 + q474
       have q476 := OAI.NumberTheory.HeckeWeil.Money.payScale 11931 10000 q475 q467 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q473
       let q477 := OAI.NumberTheory.HeckeWeil.Money.scale 82705692 1 + q102
       have q478 := OAI.NumberTheory.HeckeWeil.Money.payScale 11931 6932 q475 (q477 + q474) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82705692 q117 _ q474 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 82705692 _ _ q102 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 82705692 _)))
       have q482 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q477 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q461 _ q104 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q118 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 119320000 10000 _)))
       let q485 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q1
       have q486 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 (q477 + (q485 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 119320000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (q477 + (q485 + q461)) q2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q477 q2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q461 _ q2
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q118 _ q2 q112)))
       have q493 := fun (q447 : q2 = q2) (q448 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
         (q449 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q450 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q6)
         (q451 : q6 ≤ q1) => have q460 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q459 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q104 q2
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q118 _ q2 q112))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q447) :); have q469 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q465 q468 q448 :);
         have q479 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q476 q478 q449 :); have q480 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q469 q479 :); have q481 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q460 q480 :);
         have q483 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q482 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q477 _ q462 q6 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q102 _ _ q6
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q6))) q450 :); have q484 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q477 _ q462 q6
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q102 _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q6))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q462 _ q477 q1
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q104 _ q461 q1 q107)) q451 :); have q491 := (fun (q452 : q453 < 1) => have q487 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q486
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q477 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ q102 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 82705692 5000 _))) q452 :);
         have q488 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q484 q487 :); have q489 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q483 q488 :); have q490 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q481 q489 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q490 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q491 :)
       have q494 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q493 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q160 q165
       have q495 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ q453 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q2 q12
         (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) 1) OAI.NumberTheory.HeckeWeil.Money.DB.onePos q494
       have q496 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q168 q171
       have q497 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
       have q498 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl
       have q499 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q446 q495 q175 q496 q497 q498 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one
         (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 10) (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q2 2)
       have q500 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q309 q499 q174
       let q505 := q184 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (Nat.cast r))
       let q506 := q189 + (q505 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
       have q507 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 11570411593132 1
       have q508 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 16693015400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
         (log 1)) _ q507
       have q509 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q32 _ q508
       have q510 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q506 _ q509
       let q511 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693015400000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
         (log 1)) + q32 + q506
       have q512 := OAI.NumberTheory.HeckeWeil.Money.payScale 1669371172 6931 q511 (q93 + q506) 1 q510
       have q513 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16693015400000 16693711720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q514 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) _ q513
       have q515 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q514
       have q516 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q32 _ q515
       have q517 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q506 _ q516
       let q518 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 33386727120000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
         (log 1)) + q32 + q506
       have q519 := OAI.NumberTheory.HeckeWeil.Money.payScale 1669371172 10000 q511 q518 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q517
       have q520 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q512 q519 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
       have q524 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16695423610000 16691303510000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q525 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) _ q524
       have q526 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q525
       have q527 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q32 _ q526
       have q528 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q506 _ q527
       let q529 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16695423610000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
         (log 1)) + q32 + q506
       have q530 := OAI.NumberTheory.HeckeWeil.Money.payScale 1669130351 10000 q529 q518 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q528
       let q531 := OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16695423610000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
         (log 1)) + q32 + q506
       have q532 := OAI.NumberTheory.HeckeWeil.Money.payScale 1669130351 6932 q529 q531 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11570411593132 _ _ q506 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11570411593132 _ _ q32 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11570411593132 _ _ _ _ q507)))
       have q533 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q530 q532 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
       have q534 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16693711720000 1711890000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q535 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1)) _ q534
       have q536 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1) _ q535
       have q537 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q32 _ q536
       have q538 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q506 _ q537
       let q539 := OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693711720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
         (log 1)) + q32
       let q540 := q539 + q506
       have q541 := OAI.NumberTheory.HeckeWeil.Money.payScale 90000 19021 q540 q531 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q538
       have q542 := OAI.NumberTheory.HeckeWeil.Money.payScale 90000 4096 q540 (q539 + (q189 + (q505 + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 q506 _ q539 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q189 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q505 _ q406)))
       have q543 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q541 q542 q497
       have q544 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q533 q543
       have q545 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q539 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q189 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q505 _ q414))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ q539 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 q189 _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 q43 _ q188 _ q418))) q496
       have q546 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693711720000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q11 q31 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q10 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 _)))
       let q547 := OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log B) + q188
       let q548 := q547 + (q505 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))
       have q549 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q548 _ q546
       let q550 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q1) + q10
       have q551 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q550 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q30 _ q15 q12 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q12))
       have q552 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693711720000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log 1))) _ q551
       have q553 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q548 _ q552
       let q559 := q485 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       let q560 := q117 + q559
       let q561 := OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1 + q102
       have q562 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 q560 (q561 + q559) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 q117 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ q102 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
       let q563 := q117 + (q485 + OAI.NumberTheory.HeckeWeil.Money.scale 138640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       have q564 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 q560 q563 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 q559 _ q117 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ q485 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _)))
       let q566 := q485 + OAI.NumberTheory.HeckeWeil.Money.scale 69330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       let q567 := q117 + q566
       have q568 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 q567 q563 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ q117 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ q485 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
       have q569 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 1
       have q570 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ q569
       have q571 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q566 _ q570
       have q572 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 q567 (q561 + q566) 1 q571
       have q575 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q576 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q485 _ q575
       have q577 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q561 _ q576
       have q586 := fun (q554 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q555 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
         (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q556 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q6) (q557 : q6 ≤ q1) =>
         have q565 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q562 q564 q554 :); have q573 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q568 q572 q555 :);
         have q574 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q565 q573 :); have q578 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q577 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q561 _ q559 q6
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q102 _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q6))) q556 :); have q579 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q561 _ q559 q6 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q102 _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q6)))
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q559 _ q561 q1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q485 _ _ q1 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q1))) q557 :); have q584 := (fun
         (q558 : q1 ≤ 0) => have q580 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q559 _ q561 q1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q485 _ _ q1
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q1))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q558 :); have q581 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q579 q580 :);
         have q582 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q578 q581 :); have q583 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q574 q582 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q583 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q584 :)
       have q587 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q586 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q160 q165
       have q592 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6931 1 1
       have q593 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q592
       have q594 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q593
       have q595 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q1)
       have q596 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q595
       have q597 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q594 q596
       let q599 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q104
       let q600 := q453 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       let q601 := q599 + q600
       have q602 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q601 (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q104 + q600) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q104 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
       have q603 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q601 (q599 + (q453 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q600 _ q599 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q453 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
       have q606 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q601 (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q104 + q600) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q599 _ q600 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q104 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6932 _)))
       have q613 := fun (q588 : q2 = q2) (q589 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
         (q590 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
         have q598 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q597 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q453 _ q2
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q588) :); have q604 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q602 q603 q589 :);
         have q605 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q598 q604 :); have q607 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q603 q606 q590 :); have q611 := (fun (q591 : q2 ≤ q1) =>
         have q608 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q600 _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q453 _ q2
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2))) q596 q591 :); have q609 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q607 q608 :); have q610 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q605 q609 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q610 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q611 :)
       have q614 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q613 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
       have q615 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q1) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) q587 q614
       have q616 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q549 q553 q615
       have q617 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q545 q616
       have q618 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q544 q617
       let q619 := q550 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q12 + q15)
       let q620 := OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693711720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000
         (log 1)) + q619
       have q621 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 40960000 (log B)
       have q622 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q188 _ q621
       let q623 := q185 + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
       have q624 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q623 _ q622
       have q625 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q620 _ q624
       have q633 := fun (q626 : 0 < q25) (q627 : 0 ≤ q6) => have q631 := (fun (q628 : @LE.le ℝ _ (Nat.cast r) 0) => have q629 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q627 q628 :);
         (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q629 q626 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q631 :)
       let q638 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (q102 + OAI.NumberTheory.HeckeWeil.Money.scale 138640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       have q639 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (q102 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) q638
         (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ q102 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _)))
       have q641 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (q102 + OAI.NumberTheory.HeckeWeil.Money.scale 69330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) q638
         (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ q102 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
       have q644 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q102 _ q575
       have q645 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1) _ q644
       have q646 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q6
       have q647 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q646
       have q648 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48045692 1) _ q647
       have q654 := fun (q634 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q635 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
         (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q636 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q6) =>
         have q640 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ q569)) q639 q634 :);
         have q642 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q641 (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ q569)) q635 :);
         have q643 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q640 q642 :); have q649 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q645 q648 q636 :); have q652 := (fun (q637 : q6 < 0) =>
         have q650 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q649 (@OAI.NumberTheory.HeckeWeil.Money.payLt 9999 _ _ _ q6 _ q648 (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q637) :);
         have q651 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q643 q650 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q651 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q652 :)
       have q655 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q654 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q160
       let q659 := q19 + q188 + q623
       have q660 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 16693711720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q52
       have q661 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1) _ q660
       have q662 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q619 _ q661
       have q663 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q659 _ q662
       have q664 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693711720000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q34 q550 q12
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q33 q15 q12 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q12)))
       have q665 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q659 _ q664
       have q672 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 48045692 10000 1
       have q673 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ q672
       have q674 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q104 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q673
       have q675 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q107
       have q676 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 48055692 1 + q102) _ q675
       have q677 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q674 q676
       have q679 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q680 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ q679
       have q681 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q680
       have q682 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q117 _ q681
       let q683 := q104 + (q118 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       let q684 := q117 + q683
       let q685 := q117 + (q104 + (q118 + OAI.NumberTheory.HeckeWeil.Money.scale 138640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
       have q686 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 q684 q685 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q682
       have q688 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q689 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ q688
       have q690 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q689
       have q691 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q117 _ q690
       let q692 := q104 + (q118 + OAI.NumberTheory.HeckeWeil.Money.scale 69330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       let q693 := q117 + q692
       have q694 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 q693 q685 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q691
       have q698 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q561 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q104 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q118 _ q575))
       have q700 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q112
       have q701 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q485 _ q700
       have q702 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q561 _ q701
       have q703 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q485 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 69320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q673
       have q710 := fun (q666 : q2 = q2) (q667 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
         (q668 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q669 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ q6)
         (q670 : q6 ≤ q1) => have q678 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q677 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q561 q2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q104 q2
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q118 _ q2 q112))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q666) :); have q687 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 q117 q561 _ _ q570)) q686 q667 :); have q695 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q694
         (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 q693 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 q117 q561 q692 _ q570)) q668 :); have q696 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q687 q695 :);
         have q697 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q678 q696 :); have q699 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q698 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q561 _ q683 q6
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q102 _ _ q6 q646)) q669 :); have q708 := (fun (q671 : q2 ≤ 1) => have q704 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q702 q703 q671 :);
         have q705 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ q6 q1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q561 _ q683 q6
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q102 _ _ q6 q646)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q683 _ q561 q1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q104 q485 _ q1 q107)) q670) q704 :);
         have q706 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q699 q705 :); have q707 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q697 q706 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q707 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q708 :)
       have q711 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q710 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q160 q165
       have q712 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) OAI.NumberTheory.HeckeWeil.Money.DB.onePos q711
       have q713 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q663 q665 q712
       let q715 := q550 + q34
       let q716 := OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693711720000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
         (log 1)) + q715
       have q717 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q716 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q623 q21 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q188 q19 q21
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q22 q178 _ q21 q368)))
       have q718 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16693711720000 40960000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q719 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1)) _ q718
       have q720 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1) _ q719
       have q721 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q715 _ q720
       let q722 := q19 + (q22 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q23)
       let q723 := q722 + q623
       have q724 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q723 _ q721
       let q725 := OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693752680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
         (log 1)) + q715
       have q726 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 1 (q716 + q723) (q725 + q723) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q724
       have q727 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q726 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q723 _ q725 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q623 q27 q722 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q185 q26 _ _ q180)))
       have q728 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q20
       have q734 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q197 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 B + OAI.NumberTheory.HeckeWeil.Money.scale 2 q20)) _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q215 _ q225 q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q25))
       let q735 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q25
       have q736 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q735 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q7)
       have q737 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q197 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 B + OAI.NumberTheory.HeckeWeil.Money.scale 2 q20)) _ q736
       have q738 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q734 q737
       have q741 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 B) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q20)
       have q742 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q197) _ q741
       have q743 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q735 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q7) _ q742
       let q746 := q735 + q225
       have q747 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q746 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q197 + q278)) (q746 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 q197 + q257)) B
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ B (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q278 q257 _ B q275))
       have q748 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q197) _ q240
       have q749 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q746 _ q748
       let q751 := q215 + q225
       let q752 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q197 + q206
       have q753 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q751 + q752) (q746 + q752) q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q746 _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q215 q735 q225 q25
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q25)))
       have q754 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 B) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q20)
       have q755 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q197) _ q754
       have q756 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q751 _ q755
       have q763 := fun (q729 : q197 = q197) (q730 : q20 < q197) (q731 : q7 ≤ B) (q732 : OAI.NumberTheory.HeckeWeil.Money.scale 2 B < q20) => have q739 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q729 :);
         have q740 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q197 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q197
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q197))) q738 q739 :); have q744 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q743 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q197
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q278 q197 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q197))) q730 :); have q745 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q740 q744 :);
         have q750 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q747 q749 q732 :); have q761 := (fun (q733 : q215 < q20) => have q757 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q753 q756 q733 :);
         have q758 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q750 q757 :); have q759 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 2 _ _ _ q7 B
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q7 q736) (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ B (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q278 q257 _ B q275)) q731) q758 :);
         have q760 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q745 q759 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q760 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q761 :)
       have q767 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q24 _ q19 q23 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q22 q23
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q23)))
       have q768 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q725 _ q767
       have q769 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (log q1)
       have q770 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q10 _ q769
       have q771 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q34 _ q770
       have q772 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11570411593132 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16693752680000 (log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log 1))) _ q771
       have q773 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q28 _ q772
       have q781 := fun (q774 : 0 < q25) (q775 : @LE.le ℝ _ 0 (Nat.cast r)) => have q779 := (fun (q776 : q6 ≤ 0) => have q777 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q776 q775 :);
         (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q777 q774 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q779 :)
       have q782 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast r)
       have q783 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q782
       have q791 := fun (q5 : (¬Nat.cast r * q6 + q7 ≤ B ^ 10 * q2 ^ 2 :)) => have q301 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q300 q5 :); have q302 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q301 :);
         have q501 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q287 q288
         (OAI.NumberTheory.HeckeWeil.Money.DB.qVal 99 0) q302 hs' q171 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q500 :);
         have q502 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q501 :); have q503 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q502 :); have q504 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q183 q195 q503 :);
         have q521 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q504 q520 :); have q522 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q177 q521 :); have q523 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q60 q522 :);
         have q656 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q633 q501 q655 :); have q657 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q656 hr :); have q658 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q548 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q547 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q185 q505 _ _ q191))) q625 q657 :);
         have q714 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q658 q713 :); have q764 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q763 q288 q302 hs' q500 :);
         have q765 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q728 _ q215 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q25 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q25) 1) q174 q764 :);
         have q766 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q717 q727 q765 :); have q784 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q781 q501 q783 :); have q785 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q6) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q1) q784 q165 :); have q786 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q768 q773 q785 :);
         have q787 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q766 q786 :); have q788 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q714 q787 :); have q789 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q618 q788 :);
         have q790 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q523 q789 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q790 :)
       exact Eq.mpr (id q4) (Classical.byContradiction q791))
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q7 := OAI.NumberTheory.HeckeWeil.Money.scale 11767206747564 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16977646440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (log
       (B ^ 10)))
     let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B) + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     have q9 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 10 (q7 + q8) (q7 + (OAI.NumberTheory.HeckeWeil.Money.scale 409600000 (log B) + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (log B)
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 409600000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 409600000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 409600000 _)))
     have q10 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (log (B ^ 10) :)
     have q11 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 16977646440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q10
     have q12 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11767206747564 1) _ q11
     have q13 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q8 _ q12
     have q14 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog B 10)
     have q15 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q9 q13 q14
     let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B) + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     have q17 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16976909160000 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (log (B ^ 10))
     have q19 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q17
     have q20 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11767206747564 1) _ q19
     have q21 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q20
     let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 16976909160000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q18
     let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 11767206747564 1 + q22
     let q24 := OAI.NumberTheory.HeckeWeil.Money.scale 11767206747564 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 16977646440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q18)
     have q25 := OAI.NumberTheory.HeckeWeil.Money.payScale 368640000 2 (q23 + q16) (q24 + q16) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q21
     have q26 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q27 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q26
     have q28 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)) _ q27
     have q29 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ q28
     have q30 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q25 q29
     have q31 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q32 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q31
     have q33 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B)) _ q32
     have q34 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q33
     have q35 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q30 q34 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 1 2 24 rfl))
     let q36 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B) + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     let q37 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q22 + q36
     have q38 := OAI.NumberTheory.HeckeWeil.Money.payScale 1697764644 6931 q37 (q23 + q36) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11767206747564 _ q23 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11767206747564 _ _ q22 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 11767206747564 _)))
     have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16976909160000 16977646440000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q40 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q39
     have q41 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q40
     have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q36 _ q41
     let q43 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 33954555600000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q18) + q36
     have q44 := OAI.NumberTheory.HeckeWeil.Money.payScale 1697764644 10000 q37 q43 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q42
     have q45 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q38 q44 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
     have q46 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q35 q45
     have q47 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q15 q46
     have q48 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16979358330000 16975197270000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q49 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q48
     have q50 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q49
     have q51 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q36 _ q50
     let q52 := OAI.NumberTheory.HeckeWeil.Money.scale 16979358330000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q18
     let q53 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q52 + q36
     have q54 := OAI.NumberTheory.HeckeWeil.Money.payScale 1697519727 10000 q53 q43 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q51
     let q55 := OAI.NumberTheory.HeckeWeil.Money.scale 11767206747564 1 + q52 + q36
     have q56 := OAI.NumberTheory.HeckeWeil.Money.payScale 1697519727 6932 q53 q55 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11767206747564 _ _ q36 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11767206747564 _ _ q52 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 11767206747564 _)))
     have q57 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q54 q56 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q58 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16977646440000 1711890000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q59 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q58
     have q60 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 11767206747564 1) _ q59
     have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q36 _ q60
     let q62 := q24 + q36
     have q63 := OAI.NumberTheory.HeckeWeil.Money.payScale 90000 19021 q62 q55 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q61
     have q64 := OAI.NumberTheory.HeckeWeil.Money.payScale 90000 4096 q62 (q24 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log B) + (OAI.NumberTheory.HeckeWeil.Money.scale 737280000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 q36 _ q24 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ _ _ q26)))
     have q65 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have q66 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q63 q64 q65
     have q67 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q57 q66
     have q68 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 99 0
     have q69 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
     have q70 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q69 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B)
     have q71 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q70 hB
     have q72 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q68 q71
     have q73 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 q8 _ q24 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 _ _ _ _ q31))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 368640000 q8 _ q24 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 368640000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 368640000 _))) q72
     have q74 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (B ^ 10 :)
     have q75 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q68 q71
     have q76 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 10 q75
     have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (B ^ 10 :)
     have q82 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 D) _ q81
     have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (B ^ 10) :) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 D)
     have q99 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN B 10
     have q100 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
     have q101 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr B) q100
     have q102 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat B 9
     have q103 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q101 q102
     have q104 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q99 q103
     have q110 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log B) + (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))) _ q12
     have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 368640000 40960000 (log B)
     have q112 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 368640000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q111
     have q113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q7 _ q112
     exact fun (q1 : Nat.Primes) (q2 : q1 ∈ insert p S) => have q119 : (∀ (q3 : Pad q1), localDiff V q3 ≤ B ^ 10 :) := (fun (q3 : Pad q1) => have q4 := (@congrArg _ Prop _ _ (fun _a => _a ≤ B ^ 10 :) (@And.left _ _ (hwide _ q2) q3) :);
       let q6 := (localDiff F q3 :); have q83 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q6 + OAI.NumberTheory.HeckeWeil.Money.scale 1 B) _ q82 :);
       have q84 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 B) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6) :); have q85 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 0 (B ^ 10) + OAI.NumberTheory.HeckeWeil.Money.scale 1 D :) _ q84 :); have q90 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 1 q6 + OAI.NumberTheory.HeckeWeil.Money.scale 1 B) _ q89 :); have q91 := (OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q6) _
       (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 B) :); have q92 := (OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (B ^ 10) + OAI.NumberTheory.HeckeWeil.Money.scale 1 D :) _ q91 :);
       have q98 := (fun (q77 : (B ^ 10 < q6 :)) (q78 : q6 ≤ D) (q79 : D ≤ B) => have q86 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q83 q85 q77 :); have q87 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q85
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ D (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ D (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 D))) q78 :);
       have q88 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q86 q87 :); have q93 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q90 q92 q79 :); have q96 := (fun (q80 : (B < B ^ 10 :)) =>
       have q94 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q93 (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ B _ q92 q83 q80) :); have q95 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q88 q94 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q95 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q96 :) :); have q105 := (OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q6) q104 :); have q118 := (fun (q5 : (¬q6 ≤ B ^ 10 :)) => have q106 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q105 q5 :);
       have q107 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q106 :); have q108 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q98 q107 (hD q1 q3) hD' :); have q109 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q74 _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.Bridge.right B) q76 q108 :); have q114 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q110 q113 q109 :); have q115 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q73 q114 :);
       have q116 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q67 q115 :); have q117 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q47 q116 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q117 :) :); (Eq.mpr (id q4)
       (Classical.byContradiction q118) :) :); (And.intro (And.right (hwide _ q2)) q119 :))

end SAV.Auxiliary
