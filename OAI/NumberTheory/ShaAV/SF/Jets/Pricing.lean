-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Jets.Mount
public import OAI.NumberTheory.ShaFiniteness.Jets.Pricing

/- Modified from ShaFiniteness.Jets.Pricing; see also credits in ShaFiniteness. -/

/-!
## Height per term
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

variable {u : ParamV} {M : Type}

/-- Budget share in the switch center. -/
def shareV (u : ParamV) (s : ℝ) : u.Index → ℝ
  | none => s * u.X ^ 38
  | some _ => s / u.cap

private lemma charge_limit {s : ℝ} (hs : 0 < s)
    (i : u.Index) {j n : ℝ} (hle : j ≤ 2 * (n * u.jScale s i)) (hn : 0 ≤ n) :
    j * Raw.charge u i ≤ n * shareV u s i := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 : ℝ := Nat.cast (Param.r u.base)
   let q6 := q5 ^ 38
   let q7 := HeckeWeil.Money.scale 7098368 (Real.log q6)
   let q8 := s * n
   let q9 := Real.log q8
   let q10 := Real.log (q6 * q8)
   let q11 := HeckeWeil.Money.scale 7098368 q10
   let q12 := HeckeWeil.Money.scale 7098368 q9 + q11
   let q13 := q7 + q12
   let q14 := q5 ^ 33
   let q15 := HeckeWeil.Money.scale 7098368 (Real.log q14)
   let q16 := Real.log (q14 * j)
   let q17 := HeckeWeil.Money.scale 7098368 q16 + HeckeWeil.Money.scale 7098368 (Real.log j)
   let q18 := q13 + (q15 + q17)
   let q19 := Real.log q5
   have q20 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000012077247321579240595087937427031128278082519040 1) _
     (HeckeWeil.Money.payLeaf 0 269737984 q19)
   have q21 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) _ q20
   let q22 := Real.log q19
   let q23 := HeckeWeil.Money.scale 12077247321579240595087937427031128278082519040 q22
   let q24 := HeckeWeil.Money.NormLemma.qp 99 0 * q19
   let q25 := Real.log q24
   let q26 := HeckeWeil.Money.scale 35491840 q25 + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q27 := q23 + q26
   let q28 := q24 ^ 5
   let q29 := Real.log q28
   let q30 := HeckeWeil.Money.scale 7098368 q29
   let q31 := q28 * q8
   let q32 := HeckeWeil.Money.scale 7098368 (Real.log q31)
   let q33 := HeckeWeil.Money.NormLemma.qp 1 0 * q31
   let q34 := Real.log q33
   let q35 := q32 + HeckeWeil.Money.scale 7098368 q34
   let q36 := q30 + q35
   let q37 := q27 + q36
   let q38 : ℝ := Nat.cast u.base.t
   let q39 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q38
   let q40 := Real.log q39
   let q41 := Real.log q38
   let q42 := HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 q41
   let q43 := HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 q40 + q42
   let q44 := HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q43
   let q45 := q44 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 35491840 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q46 := q37 + q45
   have q47 := HeckeWeil.Money.payLeft _ _ _ q46 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q21)
   let q48 := HeckeWeil.Money.scale 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000012077247321579240595087937427031128278082519040 1 + HeckeWeil.Money.scale 0 q19 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log 1)))
   let q49 := HeckeWeil.Money.scale 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000012077247321579240595087937427031128278082519040 1 + HeckeWeil.Money.scale 269737984 q19
   let q50 := q49 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q18 + q46
   have q51 := HeckeWeil.Money.payScale 7098368 38 (q48 + q18 + q46) q50 q19 q47
   have q52 := HeckeWeil.Money.payLeft _ _ _ (q15 + q17) _ (@HeckeWeil.Money.payLeft 7098368 q7 _ q12 _ (@HeckeWeil.Money.payLeaf 7098368 7098368 _))
   have q53 := HeckeWeil.Money.payLeft _ _ _ q46 _ (HeckeWeil.Money.payRight _ _ _ q48 _ q52)
   have q54 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q5 38)
   let q55 := HeckeWeil.Money.scale 14196736 (Real.log q6)
   let q56 := q55 + q12
   have q57 := HeckeWeil.Money.payRight _ _ _ q56 _ (@HeckeWeil.Money.payLeft 7098368 _ q15 q17 _ (@HeckeWeil.Money.payLeaf 0 7098368 _))
   have q58 := HeckeWeil.Money.payLeft _ _ _ q46 _ (HeckeWeil.Money.payRight _ _ _ q48 _ q57)
   let q59 := q56 + (HeckeWeil.Money.scale 0 (Real.log q14) + q17)
   have q60 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000012077247321579240595087937427031128278082519040 1) _
     (HeckeWeil.Money.payLeaf 0 234246144 q19)
   have q61 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) _ q60
   have q62 := HeckeWeil.Money.payLeft _ _ _ q46 _ (HeckeWeil.Money.payLeft _ _ _ q59 _ q61)
   let q63 := HeckeWeil.Money.scale 234246144 q19
   let q64 := HeckeWeil.Money.scale 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000012077247321579240595087937427031128278082519040 1 + q63
   let q65 := q64 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q59
   have q66 := HeckeWeil.Money.payScale 7098368 33 (q48 + q59 + q46) (q65 + q46) q19 q62
   have q67 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q5 33)
   have q68 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q51 q53 q54) (HeckeWeil.Money.payLe _ _ _ _ _ _ q58 q66 q67)
   have q69 := HeckeWeil.Money.payLeft _ _ _ q45 _ (@HeckeWeil.Money.payRight 7098368 _ q36 q27 q29 (@HeckeWeil.Money.payLeft 7098368 _ q30 q35 q29 (@HeckeWeil.Money.payLeaf 0 7098368 q29)))
   let q70 := HeckeWeil.Money.scale 0 q29
   let q71 := q70 + q35
   have q72 := HeckeWeil.Money.payLeft _ _ _ q71 _ (@HeckeWeil.Money.payRight 35491840 q26 _ q23 q25 (@HeckeWeil.Money.payLeft 35491840 _ _ _ q25 (@HeckeWeil.Money.payLeaf 35491840 35491840 q25)))
   have q73 := HeckeWeil.Money.payRight _ _ _ q65 _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q72)
   let q74 := HeckeWeil.Money.scale 70983680 q25
   let q75 := q23 + (q74 + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) + q71
   let q76 := q75 + q45
   let q77 := q65 + q76
   have q78 := HeckeWeil.Money.payScale 7098368 5 (q65 + (q27 + q71 + q45)) q77 q25 q73
   have q79 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q65 _ q69) q78 (@HeckeWeil.Money.weakenEq q29 _ (@HeckeWeil.Money.DB.powLog q24 5))
   have q80 := HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278082519040 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q81 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log 1))) _
     (HeckeWeil.Money.payLeft _ _ _ q63 _ q80)
   have q82 := HeckeWeil.Money.payLeft _ _ _ q76 _ (HeckeWeil.Money.payLeft _ _ _ q59 _ q81)
   let q83 := HeckeWeil.Money.scale 12077247321579240595087937427031128278082519040 1 + q63
   let q84 := q83 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q59
   let q85 := q84 + q76
   have q86 := HeckeWeil.Money.payScale 12077247321579240595087937427031128278047027200 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q85 q77 1 q82
   have q87 := HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278047027200 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q88 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log 1)) _ q87
   have q89 := HeckeWeil.Money.payLeft _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q88)
   have q90 := HeckeWeil.Money.payScale 12077247321579240595087937427031128278047027200 1 q85 (q83 + (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q59 + q76) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q76 _ q89)
   have q91 := HeckeWeil.Money.payLe _ _ _ _ _ _ q86 q90 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q92 := HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278047027200 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q93 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q92
   have q94 := HeckeWeil.Money.payRight _ _ _ q75 _ (HeckeWeil.Money.payRight _ _ _ q44 _ q93)
   have q95 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q89) (HeckeWeil.Money.payRight _ _ _ q84 _ q94) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have q96 := HeckeWeil.Money.stepLL _ _ _ q79 (HeckeWeil.Money.stepLL _ _ _ q91 q95)
   have q97 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 12077247321579240595087937427031128278011535360
     (Real.log 1)
   have q98 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q97
   have q99 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q98
   have q100 := HeckeWeil.Money.payLeft _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q99)
   let q101 := q44 + (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 35491840 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q102 := HeckeWeil.Money.payLeft _ _ _ (q75 + q101) _ q100
   have q103 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 12077247321579240595087937427031128278011535360 _) q102 (HeckeWeil.Money.flipEq _ _ Real.log_one)
   have q104 := HeckeWeil.Money.payLeaf 0 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q105 := HeckeWeil.Money.payRight _ _ _ q23 _ (HeckeWeil.Money.payRight _ _ _ q74 _ q104)
   have q106 := HeckeWeil.Money.payLeft _ _ _ q101 _ (HeckeWeil.Money.payLeft _ _ _ q71 _ q105)
   let q107 := q83 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109753390562
     (Real.log 1))) + q59
   have q108 := HeckeWeil.Money.payLeaf 35491840 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q109 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q108
   have q110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q109
   let q111 := q23 + (q74 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
   let q112 := q111 + q71
   have q113 := HeckeWeil.Money.payRight _ _ _ q112 _ (HeckeWeil.Money.payRight _ _ _ q44 _ q110)
   let q114 := q44 + (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q115 := q112 + q114
   let q116 := q107 + q115
   have q117 := HeckeWeil.Money.payScale 35491840 1 (q107 + (q112 + q101)) q116 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q107 _ q113)
   have q118 := HeckeWeil.Money.payLeaf 35491840 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q119 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q118
   have q120 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q119
   have q121 := HeckeWeil.Money.payRight _ _ _ q112 _ (HeckeWeil.Money.payRight _ _ _ q44 _ q120)
   have q122 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q117 (HeckeWeil.Money.payRight _ _ _ q107 _ q121)
   have q123 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q107 _ q106) q122 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
   have q124 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q125 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109753390562 (Real.log 1)) _ q124
   have q126 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q125
   have q127 := HeckeWeil.Money.payLeft _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q126)
   have q128 := HeckeWeil.Money.payScale 35491840 2 q116 (q83 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426618183680
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109753390562
     (Real.log 1))) + q59 + q115) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q115 _ q127)
   have q129 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109753390562 35491840 (Real.log 1)
   have q130 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426618183680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q129
   have q131 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q130
   have q132 := HeckeWeil.Money.payLeft _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q131)
   have q133 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q128 (HeckeWeil.Money.payLeft _ _ _ q115 _ q132)
   have q134 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q107 _ q121) q133 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
   have q135 := HeckeWeil.Money.stepLL _ _ _ q103 (HeckeWeil.Money.stepLL _ _ _ q123 q134)
   have q136 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7098368 (Real.log j)) _ (HeckeWeil.Money.payLeaf 0 7098368 q16)
   have q137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log q14)) _ q136
   let q138 := q83 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426618183680
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109788882402 (Real.log 1)))
   have q139 := HeckeWeil.Money.payRight _ _ _ q138 _ (HeckeWeil.Money.payRight _ _ _ q56 _ q137)
   let q140 := HeckeWeil.Money.scale 0 q16
   have q141 := HeckeWeil.Money.payLeft _ _ _ (q140 + HeckeWeil.Money.scale 7098368 (Real.log j)) _ (HeckeWeil.Money.payLeaf 0 7098368 (Real.log q14))
   have q142 := HeckeWeil.Money.payRight _ _ _ q138 _ (HeckeWeil.Money.payRight _ _ _ q56 _ q141)
   have q143 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log j)
   have q144 := HeckeWeil.Money.payRight _ _ _ q15 _ (HeckeWeil.Money.payRight _ _ _ q140 _ q143)
   have q145 := HeckeWeil.Money.payRight _ _ _ q138 _ (HeckeWeil.Money.payRight _ _ _ q56 _ q144)
   have q146 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q115 _ q142) (HeckeWeil.Money.payLeft _ _ _ q115 _ q145)
   have q147 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.relax _ _ hs) hn
   have q148 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q5 19) q147
   have q149 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 33)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 33) (@HeckeWeil.Money.NormLemma.tr _ _ q14
     (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.qp_nat 32)) (@HeckeWeil.Money.NormLemma.rpnat q5 32))
   have q150 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr j) q149
   have q151 := HeckeWeil.Money.NormLemma.tr _ _ _ q150 (HeckeWeil.Money.NormLemma.ticomm j q14)
   have q152 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 38)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 38) (@HeckeWeil.Money.NormLemma.tr _ _ q6
     (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.qp_nat 37)) (@HeckeWeil.Money.NormLemma.rpnat q5 37))
   have q153 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q152
   have q154 := HeckeWeil.Money.NormLemma.tr _ _ _ q153 (HeckeWeil.Money.NormLemma.ticomm s q6)
   have q155 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr n) q154
   have q156 := HeckeWeil.Money.NormLemma.tr _ _ _ q155 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm n _) (@HeckeWeil.Money.NormLemma.tiass q6 s n))
   have q161 := HeckeWeil.Money.payRight _ _ _ q111 _ (@HeckeWeil.Money.payRight 7098368 _ q35 q70 q34 (@HeckeWeil.Money.payRight 7098368 _ _ q32 q34 (@HeckeWeil.Money.payLeaf 0 7098368 q34)))
   let q162 := q15 + (q140 + HeckeWeil.Money.scale 14196736 (Real.log j))
   let q163 := q56 + q162
   have q164 := HeckeWeil.Money.payRight _ _ _ (q138 + q163) _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q161)
   have q165 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426618183680 7098368 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q166 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109788882402 (Real.log 1)) _ q165
   have q167 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q166
   have q168 := HeckeWeil.Money.payLeft _ _ _ q163 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q167)
   let q169 := q32 + HeckeWeil.Money.scale 0 q34
   have q170 := HeckeWeil.Money.payLeft _ _ _ (q111 + (q70 + q169) + q114) _ q168
   have q171 := HeckeWeil.Money.payRight _ _ _ q111 _ (@HeckeWeil.Money.payRight 7098368 q169 _ q70 _ (@HeckeWeil.Money.payLeft 7098368 q32 _ _ _ (@HeckeWeil.Money.payLeaf 7098368 7098368 _)))
   let q172 := q83 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426625282048
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109788882402 (Real.log 1)))
   let q173 := q172 + q163
   have q174 := HeckeWeil.Money.payRight _ _ _ q173 _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q171)
   have q180 := fun (q175 : 0 < q14 * j) (q176 : 0 ≤ q14) => have q179 := (fun (q177 : j ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q176 q177) q175 :); (HeckeWeil.Money.refuteLe _ _ q179 :)
   have q181 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q5)
   have q182 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame q5 16) q181
   have q183 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q24 (@HeckeWeil.Money.NormLemma.co₂ _ q19 q19 _ _ (@HeckeWeil.Money.NormLemma.rr q19) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q19 _)) (HeckeWeil.Money.NormLemma.qp_nat 4)
   have q184 := HeckeWeil.Money.NormLemma.tr _ _ _ q183 (HeckeWeil.Money.NormLemma.rpnat q24 4)
   have q185 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (q19 * OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 5)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.L u) 5) q184
   have q186 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q185
   have q187 := HeckeWeil.Money.NormLemma.tr _ _ _ q186 (HeckeWeil.Money.NormLemma.ticomm s q28)
   have q188 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr n) q187
   have q189 := HeckeWeil.Money.NormLemma.tr _ _ _ q188 (@HeckeWeil.Money.NormLemma.tr _ _ q31 (@HeckeWeil.Money.NormLemma.ticomm n _) (@HeckeWeil.Money.NormLemma.tiass q28 s n))
   have q190 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q189
   have q191 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr j) q190
   have q195 := HeckeWeil.Money.payLeft _ _ _ q114 _ (@HeckeWeil.Money.payRight 7098368 _ _ q111 q29 (@HeckeWeil.Money.payLeft 7098368 q70 q30 q169 q29 (@HeckeWeil.Money.payLeaf 0 7098368 q29)))
   have q196 := HeckeWeil.Money.payLeft _ _ _ q162 _ (@HeckeWeil.Money.payRight 7098368 q12 _ q55 q9 (@HeckeWeil.Money.payLeft 7098368 _ _ q11 q9 (@HeckeWeil.Money.payLeaf 7098368 7098368 q9)))
   let q197 := q30 + q169
   have q198 := HeckeWeil.Money.payLeft _ _ _ (q111 + q197 + q114) _ (HeckeWeil.Money.payRight _ _ _ q172 _ q196)
   have q199 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q173 _ q195) q198
   have q204 := fun (q200 : 0 < q33) => have q203 := (fun (q201 : q31 ≤ 0) => have q202 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q31) q201 :); (HeckeWeil.Money.absurdLe _ _ q202 q200 :) :);
     (HeckeWeil.Money.refuteLe _ _ q203 :)
   have q209 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 35491840 35491840 q25)
   have q210 := HeckeWeil.Money.payLeft _ _ _ q197 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q209)
   let q211 := q172 + (q55 + (HeckeWeil.Money.scale 14196736 q9 + q11) + q162)
   have q212 := HeckeWeil.Money.payRight _ _ _ q211 _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q210)
   have q213 := HeckeWeil.Money.payLeft _ _ _ q114 _ (@HeckeWeil.Money.payLeft 35491840 _ q27 q197 _ (@HeckeWeil.Money.payRight 35491840 _ q26 q23 _ (@HeckeWeil.Money.payRight 35491840 _ _ _ _ q104)))
   have q214 := HeckeWeil.Money.payLeft _ _ _ q114 _ (@HeckeWeil.Money.payLeft 35491840 q27 _ q197 q22 (@HeckeWeil.Money.payLeft 35491840 q23 _ q26 q22
     (@HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278082519040 35491840 q22)))
   have q215 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q211 _ q213) (HeckeWeil.Money.payRight _ _ _ q211 _ q214)
   have q220 := fun (q216 : 0 < q28) => have q219 := (fun (q217 : q24 ≤ 0) => have q218 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.oddSame q24 2) q217 :); (HeckeWeil.Money.absurdLe _ _ q218 q216 :) :);
     (HeckeWeil.Money.refuteLe _ _ q219 :)
   have q226 := fun (q221 : 0 < q31) (q222 : 0 ≤ q8) => have q225 := (fun (q223 : q28 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q223 q222) q221 :); (HeckeWeil.Money.refuteLe _ _ q225 :)
   have q230 := HeckeWeil.Money.payLeaf 7098368 7098368 (Real.log q6)
   have q231 := HeckeWeil.Money.payLeft _ _ _ q162 _ (HeckeWeil.Money.payLeft _ _ _ q12 _ q230)
   let q232 := HeckeWeil.Money.scale 12077247321579240595087937427031128278118010880 q22 + q26
   let q233 := q232 + q197
   let q234 := q233 + q114
   have q235 := HeckeWeil.Money.payLeft _ _ _ q234 _ (HeckeWeil.Money.payRight _ _ _ q172 _ q231)
   have q236 := HeckeWeil.Money.payLeft _ _ _ q234 _ (HeckeWeil.Money.payRight _ _ _ q172 _ q196)
   have q237 := HeckeWeil.Money.payLeft _ _ _ q162 _ (@HeckeWeil.Money.payRight 7098368 q12 _ q7 q10 (@HeckeWeil.Money.payRight 7098368 q11 _ _ q10 (@HeckeWeil.Money.payLeaf 7098368 7098368 q10)))
   have q238 := HeckeWeil.Money.payLeft _ _ _ q234 _ (HeckeWeil.Money.payRight _ _ _ q172 _ q237)
   have q239 := HeckeWeil.Money.DB.rpPos _ q38 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q240 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q38 q38
     (HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q38)))
   have q241 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q240
   have q242 := HeckeWeil.Money.Translate.yes _ _ q241 (Param.r_eq u.base)
   have q243 := HeckeWeil.Money.stepTL _ _ _ q239 (HeckeWeil.Money.flipEq _ _ q242)
   have q249 := fun (q244 : 0 < q31) (q245 : 0 ≤ q28) => have q248 := (fun (q246 : q8 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q245 q246) q244 :); (HeckeWeil.Money.refuteLe _ _ q248 :)
   have q254 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998459457552702630012562980851813490984553694828002 12077247321579240595087937427031128278047027200
     (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q255 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 q40 + HeckeWeil.Money.scale 0 q41) _ q254
   have q256 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q255
   let q257 := q7 + (HeckeWeil.Money.scale 7098368 q9 + HeckeWeil.Money.scale 14196736 q10)
   let q258 := q257 + q162
   let q259 := q172 + q258
   have q260 := HeckeWeil.Money.payRight _ _ _ q259 _ (HeckeWeil.Money.payRight _ _ _ q233 _ q256)
   have q261 := HeckeWeil.Money.payLeaf 0 12077247321579240595087937427031128278047027200 q41
   have q262 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 q40) _ q261
   have q263 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q262
   have q264 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q263
   have q265 := HeckeWeil.Money.payRight _ _ _ q259 _ (HeckeWeil.Money.payRight _ _ _ q233 _ q264)
   have q266 := HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278047027200 12077247321579240595087937427031128278047027200 q40
   have q267 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q41) _ q266
   have q268 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998459457552702630012562980851813490984553694828002 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q267
   have q269 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q268
   have q270 := HeckeWeil.Money.payRight _ _ _ q259 _ (HeckeWeil.Money.payRight _ _ _ q233 _ q269)
   let q272 := HeckeWeil.Money.scale 1 q24
   let q273 := HeckeWeil.Money.scale 100 q19
   let q275 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q38)
   let q279 := HeckeWeil.Money.scale 0 q24
   let q280 := HeckeWeil.Money.scale 100 q39 + HeckeWeil.Money.scale 100 q275
   let q281 := q273 + q279 + q280
   have q282 := HeckeWeil.Money.payScale 1 1 q281 (q273 + q272 + q280) q24 (@HeckeWeil.Money.payLeft 1 _ _ _ q24 (@HeckeWeil.Money.payRight 1 _ q272 q273 q24 (@HeckeWeil.Money.payLeaf 0 1 q24)))
   have q283 := HeckeWeil.Money.payScale 1 100 q281 (HeckeWeil.Money.scale 200 q19 + q279 + q280) q19 (@HeckeWeil.Money.payLeft 100 _ _ q280 q19 (@HeckeWeil.Money.payLeft 100 q273 _ q279 q19 (@HeckeWeil.Money.payLeaf 100 100 q19)))
   have q285 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 100 q39) _ (HeckeWeil.Money.payLeaf 0 100 q275)
   have q286 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q19 + q279) _ q285
   have q287 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q275) _ (HeckeWeil.Money.payLeaf 100 100 q39)
   have q288 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q19 + q279) _ q287
   have q290 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 200 q19 + q279 + (HeckeWeil.Money.scale 200 q39 + HeckeWeil.Money.scale 0 q275))
   have q291 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q19) _ (HeckeWeil.Money.payLeaf 0 1 q24)
   have q292 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 q39 + HeckeWeil.Money.scale 0 q275) _ q291
   have q298 := fun (q271 : q272 = q273) (q274 : q275 = q39) (q276 : 0 < q24) (q277 : q19 ≤ q275) => have q284 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q282 q283 (HeckeWeil.Money.weakenEq _ _ q271) :);
     have q289 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q286 q288 (HeckeWeil.Money.weakenEq _ _ q274) :); have q293 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q19 (@HeckeWeil.Money.payLeft 100 q273 _ q272 q19
     (@HeckeWeil.Money.payLeaf 100 100 q19))) (@HeckeWeil.Money.payRight 100 _ q280 _ q275 q285) q277 :); have q297 := (fun (q278 : q39 ≤ 0) => have q294 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q39 _
     (@HeckeWeil.Money.payRight 100 _ _ _ q39 q287) (@HeckeWeil.Money.payZero 100 _) q278) q293 :); have q295 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q290 q292 q276) q294 :);
     have q296 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q284 q289) q295 :); (HeckeWeil.Money.crash _ q296 :) :); (HeckeWeil.Money.refuteLe _ _ q297 :)
   have q299 := HeckeWeil.Money.NormLemma.ticomm q38 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q300 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q301 := HeckeWeil.Money.DB.logPosLe _ _ q243 (HeckeWeil.Money.weakenEq _ _ q242)
   have q306 := HeckeWeil.Money.payLeaf 78082048 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426547200000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q307 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109788882402 (Real.log 1)) _ q306
   have q308 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q307
   have q309 := HeckeWeil.Money.payLeft _ _ _ q258 _ (HeckeWeil.Money.payRight _ _ _ q83 _ q308)
   let q310 := HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 q40
   let q311 := q233 + (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998459457552702630012562980851813490984553694828002 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + (q310 + HeckeWeil.Money.scale 0 q41) + (HeckeWeil.Money.scale 24154494643158481190175874854062256556094054400 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q312 := q83 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 78082048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109788882402
     (Real.log 1))) + q258 + q311
   have q313 := HeckeWeil.Money.payScale 17422457186352049329324779900506532426496000000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720 10000 q312 (q259 + q311) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q311 _ q309)
   have q314 := HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278082519040 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000012077247321579240595087937427031128278082519040 1
   have q315 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 78082048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109788882402 (Real.log 1))) _
     (HeckeWeil.Money.payLeft _ _ _ q63 _ q314)
   have q316 := HeckeWeil.Money.payLeft _ _ _ q311 _ (HeckeWeil.Money.payLeft _ _ _ q258 _ q315)
   let q317 := HeckeWeil.Money.scale 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000024154494643158481190175874854062256556165038080 1 + q63
   let q318 := q317 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 78082048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109788882402 (Real.log 1)))
   let q319 := q318 + q258
   have q320 := HeckeWeil.Money.payScale 17422457186352049329324779900506532426496000000000000000000000000000000000000000000000000000000000001742245718635204932932477990050653242654720 6932 q312 (q319 + q311) 1 q316
   have q321 := HeckeWeil.Money.payLt _ _ _ _ _ _ q313 q320 HeckeWeil.Money.LogConst.upper
   have q322 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 70983680 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q92
   have q323 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998459457552702630012562980851813490984553694828002 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + (q310 + HeckeWeil.Money.scale 0 q41)) _ q322
   have q324 := HeckeWeil.Money.payRight _ _ _ q319 _ (HeckeWeil.Money.payRight _ _ _ q233 _ q323)
   have q325 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998459457552702630012562980851813490984553694828002 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q310 _ q261)
   have q326 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q325
   have q327 := HeckeWeil.Money.payRight _ _ _ q319 _ (HeckeWeil.Money.payRight _ _ _ q233 _ q326)
   have q328 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q329 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q330 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q329
   have q331 := HeckeWeil.Money.NormLemma.tr _ _ _ q330 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q332 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q331
   have q333 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q332) (HeckeWeil.Money.NormLemma.rr q38)
   have q334 := HeckeWeil.Money.Translate.yes _ _ q333 (Param.t_big u.base)
   have q335 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q334
   have q336 := HeckeWeil.Money.payRight _ _ _ q30 _ (@HeckeWeil.Money.payRight 7098368 _ _ q32 q34 (@HeckeWeil.Money.payLeaf 0 7098368 q34))
   let q337 := q310 + q42
   let q338 := HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998459457552702630012562980851813490984553694828002 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q337 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q339 := HeckeWeil.Money.payLeft _ _ _ q338 _ (HeckeWeil.Money.payRight _ _ _ q232 _ q336)
   let q340 := q15 + (q140 + HeckeWeil.Money.scale 7098368 (Real.log j))
   have q341 := HeckeWeil.Money.payRight _ _ _ (q318 + (q257 + q340)) _ q339
   have q346 := HeckeWeil.Money.payLeft _ _ _ q340 _ (@HeckeWeil.Money.payRight 7098368 q12 _ q7 q10 (@HeckeWeil.Money.payRight 7098368 q11 _ _ q10 (@HeckeWeil.Money.payLeaf 7098368 7098368 q10)))
   let q347 := q232 + q36
   let q348 := q347 + q338
   have q349 := HeckeWeil.Money.payLeft _ _ _ q348 _ (HeckeWeil.Money.payRight _ _ _ q318 _ q346)
   have q350 := HeckeWeil.Money.payLeft _ _ _ q348 _ (@HeckeWeil.Money.payRight 7098368 _ q18 q318 q16 (@HeckeWeil.Money.payRight 7098368 q340 _ q13 q16 (@HeckeWeil.Money.payRight 7098368 _ q17 q15 q16 q136)))
   have q352 := HeckeWeil.Money.payLeaf 0 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998459457552702630012562980851813490984553694828002 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q353 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q337 _ q352)
   have q354 := HeckeWeil.Money.payRight _ _ _ (q318 + q18) _ (HeckeWeil.Money.payRight _ _ _ q347 _ q353)
   have q355 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998483612047345788493753156726667553241109788882402 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998459457552702630012562980851813490984553694828002
     (Real.log 1)
   have q356 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 78082048 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q355
   have q357 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q356
   have q358 := HeckeWeil.Money.payLeft _ _ _ q18 _ (HeckeWeil.Money.payRight _ _ _ q317 _ q357)
   have q359 := HeckeWeil.Money.payLeft _ _ _ (q347 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q337 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q358
   have q360 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q366 := fun (q361 : 0 < q39) (q362 : 0 ≤ q38) => have q365 := (fun (q363 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q363 q362) q361 :);
     (HeckeWeil.Money.refuteLe _ _ q365 :)
   have q367 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q38)
   have q376 := fun (q368 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q369 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q371 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
     (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q368 :);
     have q372 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _
     (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q369 :); have q375 := (fun (q370 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q373 := (HeckeWeil.Money.stepTL _ _ _ q372
     (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q370) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q371 q373) :) :); (HeckeWeil.Money.refuteLe _ _ q375 :)
   have q377 := HeckeWeil.Money.protectCut _ q376 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q379 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278047027200 _ q310 q42 q40 q266)
   have q380 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q379
   let q381 := q317 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 78082048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 348449143727040986586495598010130648529919999999999999999999999999999999999999999999999999999999996943069600048418506316137578481044225663483710404 (Real.log 1))) + q18
   have q382 := HeckeWeil.Money.payRight _ _ _ q381 _ (HeckeWeil.Money.payRight _ _ _ q347 _ q380)
   let q383 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q43 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q384 := HeckeWeil.Money.payLeft _ _ _ q383 _ (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278047027200 q232 _ q36 q22 (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278047027200 _ _ q26 q22
     (@HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278118010880 12077247321579240595087937427031128278047027200 q22)))
   have q388 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q275) _ (HeckeWeil.Money.payLeaf 0 1 q39)
   have q389 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q19) _ q388
   have q390 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q39) _ (HeckeWeil.Money.payLeaf 1 1 q275)
   have q391 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q19) _ q390
   have q396 := fun (q385 : q275 = q39) (q386 : q275 ≤ q19) => have q392 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q389 q391 (HeckeWeil.Money.flipEq _ _ q385) :); have q395 := (fun (q387 : q19 < q39) =>
     have q393 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q275 q19 q391 (@HeckeWeil.Money.payLeft 1 _ _ _ q19 (@HeckeWeil.Money.payLeaf 1 1 q19)) q386) (@HeckeWeil.Money.payLt 0 _ _ _ q19 q39
     (@HeckeWeil.Money.payLeft 1 _ _ _ q19 (@HeckeWeil.Money.payLeaf 1 1 q19)) q389 q387) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q392 q393) :) :); (HeckeWeil.Money.refuteLt _ _ q395 :)
   have q397 := HeckeWeil.Money.DB.logPosLe _ _ q239 (HeckeWeil.Money.flipEq _ _ q242)
   have q398 := HeckeWeil.Money.protectCut _ q396 (HeckeWeil.Money.DB.rpLog _ _ _ q299 q300) q397
   have q402 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1)
   have q403 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 78082048 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q402
   have q404 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q403
   have q405 := HeckeWeil.Money.payLeft _ _ _ q18 _ (HeckeWeil.Money.payRight _ _ _ q317 _ q404)
   let q406 := HeckeWeil.Money.scale 24154494643158481190175874854062256556165038080 q22 + q26 + q36
   let q407 := q406 + q383
   have q408 := HeckeWeil.Money.payLeaf 78082048 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q409 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log 1)) _ q408
   have q410 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q409
   have q411 := HeckeWeil.Money.payLeft _ _ _ q18 _ (HeckeWeil.Money.payRight _ _ _ q317 _ q410)
   let q412 := q317 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831819937250
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q18
   have q413 := HeckeWeil.Money.payScale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 1
     (q317 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 78082048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q18 + q407) (q412 + q407) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q407 _ q411)
   have q414 := HeckeWeil.Money.payLeaf 0 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q415 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q414)
   have q416 := HeckeWeil.Money.payRight _ _ _ q412 _ (HeckeWeil.Money.payRight _ _ _ q406 _ q415)
   have q422 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
   have q426 := fun (q417 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q418 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q420 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q417 :); have q421 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 13385692 _))) q418 :); have q425 := (fun (q419 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q423 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q422 q419 :); have q424 := (HeckeWeil.Money.stepTT _ _ _ q420 (HeckeWeil.Money.stepTL _ _ _ q421 q423) :);
     (HeckeWeil.Money.crash _ q424 :) :); (HeckeWeil.Money.refuteLe _ _ q425 :)
   have q427 := HeckeWeil.Money.protectCut _ q426 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q428 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q360 1) HeckeWeil.Money.DB.onePos q427
   have q429 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q407 _ q405) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q413 q416) q428
   let q430 := q44 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 70983680 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 35491840 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q431 := HeckeWeil.Money.payLeft _ _ _ q430 _ (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278082519040 q27 _ q36 q22 (@HeckeWeil.Money.payLeft 12077247321579240595087937427031128278082519040 q23 _ q26 q22
     (@HeckeWeil.Money.payLeaf 12077247321579240595087937427031128278082519040 12077247321579240595087937427031128278082519040 q22)))
   let q432 := q64 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426382374370
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q18
   have q433 := HeckeWeil.Money.payLeaf 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000012077247321579240595087937427031128278082519040 12077247321579240595087937427031128278082519040 1
   have q434 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426382374370
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log 1))) _
     (HeckeWeil.Money.payLeft _ _ _ q63 _ q433)
   let q435 := q406 + q430
   have q436 := HeckeWeil.Money.payLeft _ _ _ q435 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q434)
   have q437 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q432 _ q431) q436
   have q438 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831819937250 1545887657162142796171255990659984419594562437120
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q439 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log 1)) _ q438
   have q440 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q439
   have q441 := HeckeWeil.Money.payLeft _ _ _ q18 _ (HeckeWeil.Money.payRight _ _ _ q317 _ q440)
   let q442 := q412 + q435
   have q443 := HeckeWeil.Money.payScale 12077247321579240595087937427031128278082519040 128 q442 (q317 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426382374370
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q18 + q435) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q435 _ q441)
   have q444 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q437 (HeckeWeil.Money.payNeg _ _ _ _ q443)
   let q445 := q37 + q430
   have q446 := HeckeWeil.Money.payScale 35491840 340282366920938463463374607431768211456 (q432 + q445) q442 (q22 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q444
   have q447 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772473215792405950879374270311282780470272000000000000000000000000000000000000000000000000000000012077247321579240595087937427031128278082519040 1) _
     (HeckeWeil.Money.payLeaf 234246144 35491840 q19)
   have q448 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426382374370
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) _ q447
   have q449 := HeckeWeil.Money.payLeft _ _ _ q445 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q448)
   have q454 := fun (q450 : 0 < q24) => have q453 := (fun (q451 : q19 ≤ 0) => have q452 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q19) q451 :); (HeckeWeil.Money.absurdLe _ _ q452 q450 :) :);
     (HeckeWeil.Money.refuteLe _ _ q453 :)
   have q457 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q109
   have q458 := HeckeWeil.Money.payRight _ _ _ q37 _ (HeckeWeil.Money.payRight _ _ _ q44 _ q457)
   let q459 := q49 + (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426382374370
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202
     (Real.log 1))) + q18
   let q460 := q459 + q46
   have q461 := HeckeWeil.Money.payScale 8665 4096 q460 (q459 + q445) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q459 _ q458)
   have q462 := HeckeWeil.Money.payLeaf 174224571863520493293247799005065324264960000000000000000000000000000000000000000000000000000000000017422457186352049329324779900506532426382374370 164825630 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q463 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324264959999999999999999999999999999999999999999999999999999999998471534800024209253158068789240522112831741855202 (Real.log 1)) _ q462
   have q464 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12077247321579240595087937427031128278047027200
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q463
   have q465 := HeckeWeil.Money.payLeft _ _ _ q18 _ (HeckeWeil.Money.payRight _ _ _ q49 _ q464)
   have q466 := HeckeWeil.Money.payScale 8665 19022 q460 q50 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q46 _ q465)
   have q467 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q473 := fun (q2 : j ≤ 2 * (n * ParamV.jScale u s none)) => have q471 := (fun (q4 : (¬j * ParamV.X u ^ 33 ≤ n * (s * ParamV.X u ^ 38) :)) => have q157 := (HeckeWeil.Money.Translate.no _ _
     (HeckeWeil.Money.Translate.r_le _ _ _ _ q151 q156) q4 :); have q158 := (HeckeWeil.Money.stepLT _ _ _ q148 (HeckeWeil.Money.refuteLe _ _ q157) :); have q159 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q158) :);
     have q160 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q115 _ q139) q146 q159 :); have q192 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.protectCut _ q180 q158 q182)
     (HeckeWeil.Money.Translate.yes _ _ q191 q2) :); have q193 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q192) :); have q194 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q164
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q170 q174) q193 :); have q205 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q204 q192) :); have q206 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q174 q199
     (HeckeWeil.Money.weakenEq _ _ q205) :); have q207 := (HeckeWeil.Money.stepLL _ _ _ q160 (HeckeWeil.Money.stepLL _ _ _ q194 q206) :); have q208 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q68 q96)
     (HeckeWeil.Money.stepLL _ _ _ q135 q207) :); have q227 := (HeckeWeil.Money.protectCut _ q226 (HeckeWeil.Money.protectCut _ q204 q192) q147 :); have q228 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q220 q227) :);
     have q229 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q212 q215 (HeckeWeil.Money.weakenEq _ _ q228) :); have q250 := (HeckeWeil.Money.protectCut _ q249 (HeckeWeil.Money.protectCut _ q204 q192) (HeckeWeil.Money.relax _ _ q227) :);
     have q251 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 38 q243) q250 :); have q252 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q251) :); have q253 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q235 q236) q238 q252 :); have q302 := (HeckeWeil.Money.protectCut _ q298 (HeckeWeil.Money.DB.mulScale 99 0 q19) (HeckeWeil.Money.DB.rpLog _ _ _ q299 q300)
     (HeckeWeil.Money.protectCut _ q220 q227) q301 :); have q303 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q302) :); have q304 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q260 q265) q270 q303 :); have q305 := (HeckeWeil.Money.stepLL _ _ _ q229 (HeckeWeil.Money.stepLL _ _ _ q253 q304) :); have q342 := (HeckeWeil.Money.DB.logPosLe _ _
     (HeckeWeil.Money.protectCut _ q180 q158 q182) (HeckeWeil.Money.Translate.yes _ _ q191 q2) :); have q343 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 7098368 _ q319 _ _ (@HeckeWeil.Money.payRight 7098368 _ q258 q318 _
     (@HeckeWeil.Money.payRight 7098368 _ q162 q257 _ q144))) q341 q342 :); have q344 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q324 q327 q335) q343 :); have q345 := (HeckeWeil.Money.stepLT _ _ _ q305
     (HeckeWeil.Money.stepTL _ _ _ q321 q344) :); have q351 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q349 q350 (@HeckeWeil.Money.DB.logPosLt _ _ q251 (HeckeWeil.Money.refuteLe _ _ q157)) :);
     have q378 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q360 _ _ _ (HeckeWeil.Money.Bridge.right 1) (HeckeWeil.Money.protectCut _ q366 q302 q367) q377 :); have q399 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
     (HeckeWeil.Money.Bridge.right q39) _ _ _ (HeckeWeil.Money.Bridge.right q19) q302 q398 :); have q400 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q382 (HeckeWeil.Money.payRight _ _ _ q381 _ q384) q399 :);
     have q401 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q354 q359 q378) q400 :); have q455 := (HeckeWeil.Money.protectCut _ q454 (HeckeWeil.Money.protectCut _ q220 q227) :);
     have q456 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q19) 128 q455 :); have q468 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q446 q449 q456)
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q461 q466 q467) :); have q469 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q351 q401) (HeckeWeil.Money.stepTL _ _ _ q429 q468) :); have q470 := (HeckeWeil.Money.stepLT _ _ _ q208
     (HeckeWeil.Money.stepTT _ _ _ q345 q469) :); (HeckeWeil.Money.crash _ q470 :) :); (@id (j * Raw.charge u none ≤ n * shareV u s none) (byContradiction q471) :)
   have q475 := fun (q1 : i = none) => @Eq.ndrec (ParamV.Index u) none (fun i => j ≤ 2 * (n * ParamV.jScale u s i) → j * Raw.charge u i ≤ n * shareV u s i) q473 i (Eq.symm q1) hle
   let q480 : ℝ := Nat.cast (ParamV.D u)
   let q481 : ℝ := Nat.cast (ParamV.cap u)
   have q490 := fun (q482 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q483 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q485 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q482 :); have q486 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q483 :); have q489 := (fun (q484 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q487 := (HeckeWeil.Money.stepTL _ _ _ q486 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q484) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q485 q487) :) :);
     (HeckeWeil.Money.refuteLe _ _ q489 :)
   have q491 := HeckeWeil.Money.protectCut _ q490 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q492 := HeckeWeil.Money.DB.mulPP _ _ q491 (@HeckeWeil.Money.stepTL _ _ q38 (@Real.exp_pos _) q334)
   have q493 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q39) _ _ _ (HeckeWeil.Money.Bridge.right q19) q492 q398
   have q498 := fun (q494 : q24 ≤ 0) => have q497 := (fun (q495 : 0 < q19) => have q496 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q19) q495 :); (HeckeWeil.Money.absurdLt _ _ q496 q494 :) :);
     (HeckeWeil.Money.refuteLt _ _ q497 :)
   let q501 := Real.log (q5 ^ 100)
   let q502 := Real.log (ParamV.P u)
   let q505 := q481⁻¹
   let q506 := Real.log q505
   let q507 := Real.log q481
   let q508 := ParamV.P u ^ 20400000
   let q509 := Real.log q508
   let q510 := q508⁻¹
   let q511 := Real.log q510
   let q512 := q480 ^ 2
   let q513 := q512⁻¹
   let q514 := Real.log q513
   let q515 := Real.log q512
   let q516 := ParamV.P u ^ 20000000
   let q517 := Real.log q516
   let q518 := Real.log (ParamV.P u ^ 2000)
   let q519 := q512 * j
   let q520 := q510 * q519
   let q521 := Real.log q520
   let q522 := Real.log q519
   let q523 := q511 + q522
   let q524 := q516 * q8
   let q525 := q513 * q524
   let q526 := HeckeWeil.Money.NormLemma.qp 1 0 * q525
   let q527 := Real.log q526
   let q528 := Real.log q525
   let q529 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q528
   let q530 := Real.log q524
   let q531 := q514 + q530
   let q532 := q517 + q9
   let q533 := Real.log (q505 * q8)
   let q534 := q506 + q9
   let q563 := HeckeWeil.Money.scale 10000 q22 + HeckeWeil.Money.scale 10000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q564 := HeckeWeil.Money.scale 10000 q40 + (HeckeWeil.Money.scale 10000 q41 + HeckeWeil.Money.scale 10000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q565 := q563 + q564
   let q566 := HeckeWeil.Money.scale 10000 (Real.log q502)
   let q567 := HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001594360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q566
   have q568 := HeckeWeil.Money.payLeaf 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105050916 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q569 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q568
   have q570 := HeckeWeil.Money.payLeft _ _ _ q565 _ (HeckeWeil.Money.payLeft _ _ _ q567 _ q569)
   let q571 := HeckeWeil.Money.scale 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105050916 1 + HeckeWeil.Money.scale 10000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q567
   let q572 := q571 + q565
   let q573 := HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105050916 1 + HeckeWeil.Money.scale 10000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q567
   have q574 := HeckeWeil.Money.payScale 10000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q572 (q573 + q565) 1 q570
   have q575 := HeckeWeil.Money.payLeaf 10000 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q576 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105050916 1) _ q575
   have q577 := HeckeWeil.Money.payLeft _ _ _ q565 _ (HeckeWeil.Money.payLeft _ _ _ q567 _ q576)
   have q578 := HeckeWeil.Money.payScale 10000 1 q572 (HeckeWeil.Money.scale 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105050916 1 + HeckeWeil.Money.scale 20000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q567 + q565)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q577
   have q580 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q581 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 q41) _ q580
   have q582 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 q40) _ q581
   have q583 := HeckeWeil.Money.payRight _ _ _ q571 _ (HeckeWeil.Money.payRight _ _ _ q563 _ q582)
   have q585 := HeckeWeil.Money.payLeaf 0 10000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q586 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 q22) _ q585
   have q587 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 q40 + (HeckeWeil.Money.scale 0 q41 + HeckeWeil.Money.scale 20000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ q586
   have q588 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
     (HeckeWeil.Money.payLeaf 0 10000 q41)
   have q589 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 q40) _ q588
   have q590 := HeckeWeil.Money.payRight _ _ _ q571 _ (HeckeWeil.Money.payRight _ _ _ q563 _ q589)
   have q591 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q571 _ q587) q590
   let q592 := HeckeWeil.Money.scale 10000 q22 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q593 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q41 + HeckeWeil.Money.scale 20000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 10000 10000 q40)
   have q594 := HeckeWeil.Money.payRight _ _ _ q571 _ (HeckeWeil.Money.payRight _ _ _ q592 _ q593)
   let q597 := q592 + (HeckeWeil.Money.scale 20000 q40 + (HeckeWeil.Money.scale 0 q41 + HeckeWeil.Money.scale 20000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
   have q598 := HeckeWeil.Money.payLeaf 0 693100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105050916 1
   have q599 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q598
   have q600 := HeckeWeil.Money.payLeft _ _ _ q597 _ (HeckeWeil.Money.payLeft _ _ _ q567 _ q599)
   let q601 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q567 + q597
   have q602 := HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000159436 6931 q601 (q571 + q597) 1 q600
   have q603 := HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001594360000 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001594360000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q604 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
     (HeckeWeil.Money.payLeft _ _ _ q566 _ q603)
   let q605 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003188720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q566) + q597
   have q606 := HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000159436 10000 q601 q605 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q597 _ q604)
   have q609 := HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001594590000 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001594130000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q610 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
     (HeckeWeil.Money.payLeft _ _ _ q566 _ q609)
   let q611 := HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001594590000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q566
   let q612 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q611 + q597
   have q613 := HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000159413 10000 q612 q605 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q597 _ q610)
   have q614 := HeckeWeil.Money.payLeaf 0 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105050916 1
   have q615 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q614
   have q616 := HeckeWeil.Money.payLeft _ _ _ q597 _ (HeckeWeil.Money.payLeft _ _ _ q611 _ q615)
   let q617 := HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105050916 1 + HeckeWeil.Money.scale 10000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q611
   have q618 := HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000159413 6932 q612 (q617 + q597) 1 q616
   have q619 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q41) _ q580
   have q620 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000 q40) _ q619
   have q621 := HeckeWeil.Money.payRight _ _ _ q617 _ (HeckeWeil.Money.payRight _ _ _ q592 _ q620)
   have q622 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
     (HeckeWeil.Money.payLeaf 0 10000 q41)
   have q623 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000 q40) _ q622
   have q624 := HeckeWeil.Money.payRight _ _ _ q617 _ (HeckeWeil.Money.payRight _ _ _ q592 _ q623)
   have q626 := HeckeWeil.Money.payRight _ _ _ q617 _ (@HeckeWeil.Money.payLeft 10000 q592 _ q564 q22 (@HeckeWeil.Money.payLeft 10000 _ _ _ q22 (@HeckeWeil.Money.payLeaf 10000 10000 q22)))
   let q628 := q592 + q564
   have q629 := HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001594530000 60000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q630 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105050916 1 + HeckeWeil.Money.scale 10000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q566 _ q629)
   let q631 := HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105050916 1 + HeckeWeil.Money.scale 10000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001594530000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q566) + q628
   have q632 := HeckeWeil.Money.payScale 10000 6 q631 (q617 + q628) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q628 _ q630)
   have q633 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log q502)
   have q634 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001594530000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q633
   have q635 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105050916 1 + HeckeWeil.Money.scale 10000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q634
   have q638 := HeckeWeil.Money.payLeaf 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001594360000 170000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q639 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105050916 1 + HeckeWeil.Money.scale 10000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q566 _ q638)
   have q640 := HeckeWeil.Money.payScale 10000 17 (q573 + q628) q631 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q628 _ q639)
   have q641 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q640 (HeckeWeil.Money.payLeft _ _ _ q628 _ q635)
   have q642 := HeckeWeil.Money.payRight _ _ _ q573 _ (HeckeWeil.Money.payLeft _ _ _ q564 _ q586)
   have q643 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right q502) 17
   have q650 := fun (q645 : 0 ≤ q39) (q646 : 0 < q38) => have q649 := (fun (q647 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ q647 q646) q645 :);
     (HeckeWeil.Money.refuteLt _ _ q649 :)
   have q658 := fun (q499 : q272 = q273 → q275 = q39 → 0 < q24 → q19 ≤ q275 → 0 < q39) (q500 : q501 = q273 → q272 = q273 → q501 ≤ q502 → 0 < q24 → HeckeWeil.Money.scale 32 q19 ≤ q502)
     (q503 : q501 = q273 → q272 = q273 → q501 ≤ q502 → 0 < q24 → HeckeWeil.Money.scale 64 q19 < q502)
     (q504 : q506 = -q507 → q509 = HeckeWeil.Money.scale 20400000 q502 → q511 = -q509 → q514 = -q515 → q517 = HeckeWeil.Money.scale 20000000 q502 → q518 = HeckeWeil.Money.scale 2000 q502 → q521 = q523 → q522 = q515 + Real.log j → q527 = q529 → q528 = q531 → q530 = q532 → q533 = q534 → Real.log j ≤ q527 → q507 ≤ q518 → q533 < q521 → 0 ≤ Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0) → HeckeWeil.Money.scale 131072 q502 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (q535 : q39 ≤ q19) (q536 : q533 < q521) (q537 : q533 = q534) (q538 : q530 = q532) (q539 : q528 = q531)
     (q540 : q527 = q529) (q541 : q507 ≤ q518) (q542 : Real.log j ≤ q527) (q543 : q522 = q515 + Real.log j) (q544 : q521 = q523) (q545 : q501 ≤ q502) (q546 : q19 ≤ q275) (q547 : q275 = q39) (q548 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q41) (q549 : 0 < q38) (q550 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q551 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q552 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q553 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q554 : q518 = HeckeWeil.Money.scale 2000 q502) (q555 : q272 = q273) (q556 : q501 = q273) (q557 : q517 = HeckeWeil.Money.scale 20000000 q502) (q558 : q514 = -q515) (q559 : q511 = -q509)
     (q560 : q509 = HeckeWeil.Money.scale 20400000 q502) (q561 : q506 = -q507) => have q579 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q574 q578 (@HeckeWeil.Money.flipEq _ _ q553) :); have q584 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q577 q583
     (@HeckeWeil.Money.flipEq _ _ q552) :); have q625 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q613 q618 q550) (HeckeWeil.Money.payLe _ _ _ _ _ _ q621 q624 q548) :); have q657 := (fun (q562 : 0 < q24) =>
     have q595 := (HeckeWeil.Money.DB.mulLogP _ _ (q499 q555 q547 q562 q546) :); have q596 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q591 q594 (HeckeWeil.Money.flipEq _ _ q595) :); have q607 := (HeckeWeil.Money.stepLT _ _ _ q596
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q602 q606 q551) :); have q608 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q579 q584) q607 :); have q627 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ q617 q40 (@HeckeWeil.Money.payRight 10000 q564 _ q592 q40 (@HeckeWeil.Money.payLeft 10000 _ _ _ q40 (HeckeWeil.Money.payLeaf 10000 10000 q40)))) q626 (@HeckeWeil.Money.Bridge.cmpLe _ q39 q40
     (HeckeWeil.Money.Bridge.right q39) _ q19 q22 (HeckeWeil.Money.Bridge.right q19) (q499 q555 q547 q562 q546) q535) :); have q636 := (HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 q19) _
     (@HeckeWeil.Money.Bridge.dyadic _ q19 q22 (HeckeWeil.Money.Bridge.right q19) 6) _ _ _ (HeckeWeil.Money.Bridge.right q502) (@HeckeWeil.Money.protectCut _ q454 q562) (q503 q556 q555 q545 q562) :);
     have q637 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q632 q626) (HeckeWeil.Money.payLeft _ _ _ q628 _ q635) q636 :); have q644 := (HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 q19) _
     (@HeckeWeil.Money.Bridge.dyadic _ q19 q22 (HeckeWeil.Money.Bridge.right q19) 5) _ _ _ (HeckeWeil.Money.Bridge.right q502) (@HeckeWeil.Money.protectCut _ q454 q562) (q500 q556 q555 q545 q562) :); have q651 := (HeckeWeil.Money.relax _ _
     (q499 q555 q547 q562 q546) :); have q652 := (q504 q561 q560 q559 q558 q557 q554 q544 q543 q540 q539 q538 q537 q542 q541 q536 (HeckeWeil.Money.protectCut _ q650 q651 q549) :); have q653 := (HeckeWeil.Money.Bridge.cmpLe _
     (HeckeWeil.Money.scale 131072 q502) _ q643 _ _ _ q360 q644 q652 :); have q654 := (HeckeWeil.Money.stepTL _ _ _ q637 (HeckeWeil.Money.payLe _ _ _ _ _ _ q641 q642 q653) :); have q655 := (HeckeWeil.Money.stepTT _ _ _ q625
     (HeckeWeil.Money.stepLT _ _ _ q627 q654) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q608 q655) :) :); (HeckeWeil.Money.refuteLt _ _ q657 :)
   let q664 := HeckeWeil.Money.scale 25 q502
   let q665 := q664 + HeckeWeil.Money.scale 0 q19
   let q666 := HeckeWeil.Money.scale 17 q24
   let q667 := HeckeWeil.Money.scale 25 q501
   let q668 := q666 + q667
   let q669 := q664 + HeckeWeil.Money.scale 2500 q19
   have q670 := HeckeWeil.Money.payScale 25 100 (q665 + q668) (q669 + q668) q19 (@HeckeWeil.Money.payLeft 2500 _ _ _ q19 (@HeckeWeil.Money.payRight 2500 _ _ _ q19 (@HeckeWeil.Money.payLeaf 0 2500 q19)))
   let q672 := HeckeWeil.Money.scale 50 q501
   let q673 := q279 + q672
   let q674 := q665 + q673
   have q675 := HeckeWeil.Money.payScale 17 1 q674 (q665 + (q666 + q672)) q24 (@HeckeWeil.Money.payRight 17 _ _ q665 q24 (@HeckeWeil.Money.payLeft 17 q279 q666 _ q24 (@HeckeWeil.Money.payLeaf 0 17 q24)))
   let q676 := q664 + HeckeWeil.Money.scale 1700 q19
   have q677 := HeckeWeil.Money.payScale 17 100 q674 (q676 + q673) q19 (@HeckeWeil.Money.payLeft 1700 q665 _ q673 q19 (@HeckeWeil.Money.payRight 1700 _ _ q664 q19 (@HeckeWeil.Money.payLeaf 0 1700 q19)))
   let q680 := q279 + q667
   let q681 := q669 + q680
   have q682 := HeckeWeil.Money.payScale 25 32 (q676 + q680) q681 q19 (@HeckeWeil.Money.payLeft 800 q676 q669 _ q19 (@HeckeWeil.Money.payRight 800 _ _ q664 q19 (@HeckeWeil.Money.payLeaf 1700 800 q19)))
   have q684 := HeckeWeil.Money.payLeft _ _ _ q667 _ (HeckeWeil.Money.payLeaf 0 17 q24)
   have q689 := fun (q659 : q501 = q273) (q660 : q272 = q273) (q661 : q501 ≤ q502) (q662 : 0 < q24) => have q671 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q670 (@HeckeWeil.Money.payRight 25 q668 _ q665 q501
     (@HeckeWeil.Money.payRight 25 q667 _ q666 q501 (@HeckeWeil.Money.payLeaf 25 25 q501))) (HeckeWeil.Money.flipEq _ _ q659) :); have q678 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q675 q677 (HeckeWeil.Money.weakenEq _ _ q660) :);
     have q679 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 25 _ q673 q676 q501 (@HeckeWeil.Money.payRight 25 q667 q672 q279 q501 (@HeckeWeil.Money.payLeaf 25 25 q501))) (@HeckeWeil.Money.payLeft 25 q676 _ _ q502
     (@HeckeWeil.Money.payLeft 25 q664 _ _ q502 (@HeckeWeil.Money.payLeaf 25 25 q502))) q661 :); have q685 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 17 q681) (HeckeWeil.Money.payRight _ _ _ q669 _ q684) q662 :);
     have q688 := (fun (q663 : q502 < HeckeWeil.Money.scale 32 q19) => have q683 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 25 q676 _ _ q502 (@HeckeWeil.Money.payLeft 25 q664 _ _ q502
     (@HeckeWeil.Money.payLeaf 25 25 q502))) q682 q663 :); have q686 := (HeckeWeil.Money.stepLT _ _ _ q679 (HeckeWeil.Money.stepTT _ _ _ q683 q685) :); have q687 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q671 q678) q686 :); (HeckeWeil.Money.crash _ q687 :) :); (HeckeWeil.Money.refuteLt _ _ q688 :)
   let q695 := HeckeWeil.Money.scale 9 q24
   let q696 := q695 + q667
   have q697 := HeckeWeil.Money.payScale 25 100 (q665 + q696) (q669 + q696) q19 (@HeckeWeil.Money.payLeft 2500 q665 q669 _ q19 (@HeckeWeil.Money.payRight 2500 _ _ q664 q19 (@HeckeWeil.Money.payLeaf 0 2500 q19)))
   have q699 := HeckeWeil.Money.payScale 9 1 q674 (q665 + (q695 + q672)) q24 (@HeckeWeil.Money.payRight 9 q673 _ q665 q24 (@HeckeWeil.Money.payLeft 9 q279 q695 q672 q24 (@HeckeWeil.Money.payLeaf 0 9 q24)))
   let q700 := q664 + HeckeWeil.Money.scale 900 q19
   have q701 := HeckeWeil.Money.payScale 9 100 q674 (q700 + q673) q19 (@HeckeWeil.Money.payLeft 900 q665 _ q673 q19 (@HeckeWeil.Money.payRight 900 _ _ q664 q19 (@HeckeWeil.Money.payLeaf 0 900 q19)))
   have q703 := HeckeWeil.Money.payRight _ _ _ q279 _ (HeckeWeil.Money.payLeaf 25 25 q501)
   have q705 := HeckeWeil.Money.payRight _ _ _ q664 _ (HeckeWeil.Money.payLeaf 900 1600 q19)
   have q706 := HeckeWeil.Money.payScale 25 64 (q700 + q680) q681 q19 (HeckeWeil.Money.payLeft _ _ _ q680 _ q705)
   have q708 := HeckeWeil.Money.payLeft _ _ _ q667 _ (HeckeWeil.Money.payLeaf 0 9 q24)
   have q713 := fun (q690 : q501 = q273) (q691 : q272 = q273) (q692 : q501 ≤ q502) (q693 : 0 < q24) => have q698 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q697 (@HeckeWeil.Money.payRight 25 q696 _ q665 q501
     (@HeckeWeil.Money.payRight 25 q667 q672 q695 q501 (@HeckeWeil.Money.payLeaf 25 25 q501))) (HeckeWeil.Money.flipEq _ _ q690) :); have q702 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q699 q701 (HeckeWeil.Money.weakenEq _ _ q691) :);
     have q704 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q700 _ q703) (@HeckeWeil.Money.payLeft 25 q700 _ q680 q502 (@HeckeWeil.Money.payLeft 25 q664 _ _ q502 (@HeckeWeil.Money.payLeaf 25 25 q502))) q692 :);
     have q709 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 9 q681) (HeckeWeil.Money.payRight _ _ _ q669 _ q708) q693 :); have q712 := (fun (q694 : q502 ≤ HeckeWeil.Money.scale 64 q19) =>
     have q707 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 25 q700 _ q680 q502 (@HeckeWeil.Money.payLeft 25 q664 _ _ q502 (@HeckeWeil.Money.payLeaf 25 25 q502))) q706 q694 :);
     have q710 := (HeckeWeil.Money.stepLT _ _ _ q704 (HeckeWeil.Money.stepLT _ _ _ q707 q709) :); have q711 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q698 q702) q710 :); (HeckeWeil.Money.crash _ q711 :) :);
     (HeckeWeil.Money.refuteLe _ _ q712 :)
   let q731 := HeckeWeil.Money.scale 8192 q9 + HeckeWeil.Money.scale 8192 q533
   let q732 := HeckeWeil.Money.scale 8192 q509
   let q733 := q732 + (HeckeWeil.Money.scale 8192 q511 + HeckeWeil.Money.scale 8192 q515)
   let q734 := q731 + q733
   have q735 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192 q506) _ (HeckeWeil.Money.payLeaf 8192 8192 q507)
   have q736 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 167116800000 q502 + HeckeWeil.Money.scale 24875 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q735
   let q737 := HeckeWeil.Money.scale 8192 q522
   let q738 := q737 + HeckeWeil.Money.scale 8192 (Real.log j)
   let q739 := HeckeWeil.Money.scale 8192 q521
   let q740 := HeckeWeil.Money.scale 8192 q530
   let q741 := HeckeWeil.Money.scale 8192 q517 + q740
   let q742 := HeckeWeil.Money.scale 8192 q528
   let q743 := HeckeWeil.Money.scale 8192 q527
   let q744 := q742 + (q743 + HeckeWeil.Money.scale 8192 q518)
   let q745 := q741 + q744
   let q746 := q738 + (q739 + HeckeWeil.Money.scale 8192 q514) + q745
   have q747 := HeckeWeil.Money.payLeft _ _ _ q746 _ (HeckeWeil.Money.payLeft _ _ _ q734 _ q736)
   have q748 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 16384 q507) _ (HeckeWeil.Money.payLeaf 8192 8192 q506)
   have q749 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 167116800000 q502 + HeckeWeil.Money.scale 24875 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q748
   have q750 := HeckeWeil.Money.payLeft _ _ _ q746 _ (HeckeWeil.Money.payLeft _ _ _ q734 _ q749)
   have q752 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24875 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 167116800000 q502)
   let q753 := HeckeWeil.Money.scale 16384 q506 + HeckeWeil.Money.scale 16384 q507
   have q754 := HeckeWeil.Money.payLeft _ _ _ q734 _ (HeckeWeil.Money.payLeft _ _ _ q753 _ q752)
   let q755 := HeckeWeil.Money.scale 0 q502 + HeckeWeil.Money.scale 24875 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q753
   have q756 := HeckeWeil.Money.payScale 8192 20400000 (q755 + q734 + q746) (HeckeWeil.Money.scale 167116800000 q502 + HeckeWeil.Money.scale 24875 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q753 + q734 + q746) q502
     (HeckeWeil.Money.payLeft _ _ _ q746 _ q754)
   have q757 := HeckeWeil.Money.payRight _ _ _ q755 _ (@HeckeWeil.Money.payRight 8192 q733 _ q731 q509 (@HeckeWeil.Money.payLeft 8192 q732 _ _ q509 (@HeckeWeil.Money.payLeaf 8192 8192 q509)))
   have q759 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192 q515) _ (HeckeWeil.Money.payLeaf 0 8192 q511)
   have q760 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16384 q509) _ q759
   have q761 := HeckeWeil.Money.payRight _ _ _ q755 _ (HeckeWeil.Money.payRight _ _ _ q731 _ q760)
   have q762 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q511 + HeckeWeil.Money.scale 8192 q515) _ (HeckeWeil.Money.payLeaf 8192 8192 q509)
   have q763 := HeckeWeil.Money.payRight _ _ _ q755 _ (HeckeWeil.Money.payRight _ _ _ q731 _ q762)
   have q764 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q746 _ q763)
   have q766 := HeckeWeil.Money.payLeft _ _ _ q745 _ (@HeckeWeil.Money.payRight 8192 _ _ q738 q514 (@HeckeWeil.Money.payRight 8192 _ _ q739 q514 (@HeckeWeil.Money.payLeaf 0 8192 q514)))
   have q767 := HeckeWeil.Money.payRight _ _ _ (q755 + (q731 + (q732 + (HeckeWeil.Money.scale 0 q511 + HeckeWeil.Money.scale 8192 q515)))) _ q766
   have q768 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q511) _ (HeckeWeil.Money.payLeaf 0 8192 q515)
   have q769 := HeckeWeil.Money.payRight _ _ _ q731 _ (HeckeWeil.Money.payRight _ _ _ q732 _ q768)
   let q770 := q738 + (q739 + HeckeWeil.Money.scale 0 q514)
   have q771 := HeckeWeil.Money.payLeft _ _ _ (q770 + q745) _ (HeckeWeil.Money.payRight _ _ _ q755 _ q769)
   have q774 := HeckeWeil.Money.payRight _ _ _ q770 _ (@HeckeWeil.Money.payLeft 8192 _ q741 q744 q517 (@HeckeWeil.Money.payLeft 8192 _ _ q740 q517 (@HeckeWeil.Money.payLeaf 0 8192 q517)))
   let q775 := q731 + (q732 + (HeckeWeil.Money.scale 0 q511 + HeckeWeil.Money.scale 0 q515))
   let q776 := q755 + q775
   have q777 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24875 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 163840000000 q502)
   have q778 := HeckeWeil.Money.payLeft _ _ _ q775 _ (HeckeWeil.Money.payLeft _ _ _ q753 _ q777)
   let q779 := HeckeWeil.Money.scale 0 q517 + q740
   let q780 := q770 + (q779 + q744)
   let q781 := HeckeWeil.Money.scale 163840000000 q502 + HeckeWeil.Money.scale 24875 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q753 + q775
   have q782 := HeckeWeil.Money.payScale 8192 20000000 (q776 + q780) (q781 + q780) q502 (HeckeWeil.Money.payLeft _ _ _ q780 _ q778)
   have q784 := HeckeWeil.Money.payRight _ _ _ q779 _ (@HeckeWeil.Money.payRight 8192 _ _ q742 q518 (@HeckeWeil.Money.payRight 8192 _ _ q743 q518 (@HeckeWeil.Money.payLeaf 0 8192 q518)))
   have q785 := HeckeWeil.Money.payRight _ _ _ q781 _ (HeckeWeil.Money.payRight _ _ _ q770 _ q784)
   have q786 := HeckeWeil.Money.payLeaf 163840000000 16384000 q502
   have q787 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 24875 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q786
   have q788 := HeckeWeil.Money.payLeft _ _ _ q775 _ (HeckeWeil.Money.payLeft _ _ _ q753 _ q787)
   let q789 := q742 + (q743 + HeckeWeil.Money.scale 0 q518)
   let q790 := q779 + q789
   let q791 := q770 + q790
   let q792 := HeckeWeil.Money.scale 163856384000 q502
   let q793 := q792 + HeckeWeil.Money.scale 24875 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q753
   let q794 := q793 + q775
   have q795 := HeckeWeil.Money.payScale 8192 2000 (q781 + q791) (q794 + q791) q502 (HeckeWeil.Money.payLeft _ _ _ q791 _ q788)
   have q797 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q514) _ (HeckeWeil.Money.payLeaf 0 8192 q521)
   have q798 := HeckeWeil.Money.payLeft _ _ _ q790 _ (HeckeWeil.Money.payRight _ _ _ q738 _ q797)
   have q799 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q515) _ (HeckeWeil.Money.payLeaf 0 8192 q511)
   have q800 := HeckeWeil.Money.payRight _ _ _ q731 _ (HeckeWeil.Money.payRight _ _ _ q732 _ q799)
   let q801 := HeckeWeil.Money.scale 0 q521
   let q802 := q801 + HeckeWeil.Money.scale 0 q514
   let q803 := q738 + q802 + q790
   have q804 := HeckeWeil.Money.payLeft _ _ _ q803 _ (HeckeWeil.Money.payRight _ _ _ q793 _ q800)
   have q805 := HeckeWeil.Money.payLeft _ _ _ q790 _ (@HeckeWeil.Money.payLeft 8192 q738 _ q802 q522 (@HeckeWeil.Money.payLeft 8192 q737 _ _ q522 (@HeckeWeil.Money.payLeaf 8192 8192 q522)))
   have q806 := HeckeWeil.Money.payRight _ _ _ (q793 + (q731 + (q732 + (HeckeWeil.Money.scale 8192 q511 + HeckeWeil.Money.scale 0 q515)))) _ q805
   have q808 := HeckeWeil.Money.payRight _ _ _ q793 _ (@HeckeWeil.Money.payRight 8192 _ q733 q731 q515 (@HeckeWeil.Money.payRight 8192 _ _ q732 q515 (@HeckeWeil.Money.payRight 8192 _ _ _ q515 (HeckeWeil.Money.payLeaf 0 8192 q515))))
   have q809 := HeckeWeil.Money.payLeft _ _ _ q790 _ (@HeckeWeil.Money.payLeft 8192 q738 _ q802 _ (@HeckeWeil.Money.payRight 8192 _ _ q737 _ (@HeckeWeil.Money.payLeaf 8192 8192 _)))
   let q810 := q793 + q734
   have q811 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q803 _ q808) (HeckeWeil.Money.payRight _ _ _ q810 _ q809)
   have q814 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q518) _ (HeckeWeil.Money.payLeaf 0 8192 q527)
   have q815 := HeckeWeil.Money.payRight _ _ _ q779 _ (HeckeWeil.Money.payRight _ _ _ q742 _ q814)
   let q816 := q737 + HeckeWeil.Money.scale 16384 (Real.log j)
   let q817 := q816 + q802
   have q818 := HeckeWeil.Money.payRight _ _ _ q810 _ (HeckeWeil.Money.payRight _ _ _ q817 _ q815)
   have q819 := HeckeWeil.Money.payLeaf 24875 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q820 := HeckeWeil.Money.payLeft _ _ _ q753 _ (HeckeWeil.Money.payRight _ _ _ q792 _ q819)
   let q821 := q742 + (HeckeWeil.Money.scale 0 q527 + HeckeWeil.Money.scale 0 q518)
   let q822 := q779 + q821
   have q823 := HeckeWeil.Money.payLeft _ _ _ (q817 + q822) _ (HeckeWeil.Money.payLeft _ _ _ q734 _ q820)
   have q824 := HeckeWeil.Money.payRight _ _ _ q817 _ (@HeckeWeil.Money.payRight 8192 q821 _ q779 q528 (@HeckeWeil.Money.payLeft 8192 q742 _ _ q528 (@HeckeWeil.Money.payLeaf 8192 8192 q528)))
   let q825 := q792 + HeckeWeil.Money.scale 33067 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q826 := q825 + q753
   let q827 := q826 + q734
   have q828 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q823 (HeckeWeil.Money.payRight _ _ _ q827 _ q824)
   have q830 := HeckeWeil.Money.payLeft _ _ _ q822 _ (@HeckeWeil.Money.payRight 8192 q802 _ q816 q514 (@HeckeWeil.Money.payRight 8192 _ _ q801 q514 (@HeckeWeil.Money.payLeaf 0 8192 q514)))
   let q831 := q801 + HeckeWeil.Money.scale 8192 q514
   let q832 := q816 + q831
   have q833 := HeckeWeil.Money.payRight _ _ _ q832 _ (@HeckeWeil.Money.payLeft 8192 q779 _ q821 q530 (@HeckeWeil.Money.payRight 8192 q740 _ _ q530 (@HeckeWeil.Money.payLeaf 8192 8192 q530)))
   have q834 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q827 _ q830) (HeckeWeil.Money.payRight _ _ _ q827 _ q833)
   have q836 := HeckeWeil.Money.payLeft _ _ _ q740 _ (HeckeWeil.Money.payLeaf 0 8192 q517)
   have q837 := HeckeWeil.Money.payRight _ _ _ q832 _ (HeckeWeil.Money.payLeft _ _ _ q821 _ q836)
   have q838 := HeckeWeil.Money.payRight _ _ _ q826 _ (@HeckeWeil.Money.payLeft 8192 q731 _ q733 q9 (@HeckeWeil.Money.payLeft 8192 _ _ _ q9 (@HeckeWeil.Money.payLeaf 8192 8192 q9)))
   let q839 := q741 + q821
   let q840 := q832 + q839
   have q841 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q827 _ q837) (HeckeWeil.Money.payLeft _ _ _ q840 _ q838)
   have q843 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 8192 _ q827 q840 q506 (@HeckeWeil.Money.payLeft 8192 _ q826 q734 q506 (@HeckeWeil.Money.payRight 8192 _ q753 q825 q506 q748)))
     (HeckeWeil.Money.payLeft _ _ _ q840 _ q838)
   let q844 := q825 + (HeckeWeil.Money.scale 8192 q506 + HeckeWeil.Money.scale 16384 q507)
   have q845 := HeckeWeil.Money.payRight _ _ _ q844 _ (@HeckeWeil.Money.payLeft 8192 q731 _ q733 q533 (@HeckeWeil.Money.payRight 8192 _ _ _ q533 (@HeckeWeil.Money.payLeaf 8192 8192 q533)))
   have q848 := HeckeWeil.Money.payRight _ _ _ q737 _ (HeckeWeil.Money.payLeaf 8192 8192 (Real.log j))
   have q849 := HeckeWeil.Money.payLeft _ _ _ q839 _ (HeckeWeil.Money.payLeft _ _ _ q831 _ q848)
   let q850 := HeckeWeil.Money.scale 8192 q9 + HeckeWeil.Money.scale 16384 q533 + q733
   let q851 := q844 + q850
   have q853 := HeckeWeil.Money.payRight _ _ _ q741 _ (@HeckeWeil.Money.payRight 8192 _ _ q742 q518 (@HeckeWeil.Money.payRight 8192 _ _ q743 q518 (@HeckeWeil.Money.payLeaf 0 8192 q518)))
   let q854 := q738 + q831
   let q855 := HeckeWeil.Money.scale 8192 q506 + HeckeWeil.Money.scale 8192 q507
   let q856 := q825 + q855
   have q857 := HeckeWeil.Money.payRight _ _ _ (q856 + q850) _ (HeckeWeil.Money.payRight _ _ _ q854 _ q853)
   have q859 := HeckeWeil.Money.payRight _ _ _ q856 _ (@HeckeWeil.Money.payLeft 8192 q731 _ q733 q533 (@HeckeWeil.Money.payRight 8192 _ _ _ q533 (@HeckeWeil.Money.payLeaf 8192 8192 q533)))
   have q860 := HeckeWeil.Money.payLeft _ _ _ (q854 + q745) _ q859
   have q861 := HeckeWeil.Money.payRight _ _ _ (q856 + q734) _ (@HeckeWeil.Money.payLeft 8192 q854 _ q745 q521 (@HeckeWeil.Money.payRight 8192 q831 _ q738 q521 (@HeckeWeil.Money.payLeft 8192 q801 q739 _ q521
     (HeckeWeil.Money.payLeaf 0 8192 q521))))
   have q862 := HeckeWeil.Money.payLeft _ _ _ q734 _ (@HeckeWeil.Money.payLeft 24875 _ q825 q855 _ (@HeckeWeil.Money.payRight 24875 _ _ q792 _ (@HeckeWeil.Money.payLeaf 8192 24875 _)))
   have q863 := HeckeWeil.Money.payLeaf 163856384000 3260416000 q502
   have q864 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q863
   have q865 := HeckeWeil.Money.payLeft _ _ _ q734 _ (HeckeWeil.Money.payLeft _ _ _ q855 _ q864)
   have q866 := HeckeWeil.Money.payScale 24875 131072 (q792 + HeckeWeil.Money.scale 8192 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q855 + q734 + q746) (HeckeWeil.Money.scale 167116800000 q502 + HeckeWeil.Money.scale 8192 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q855 + q734 + q746) q502 (HeckeWeil.Money.payLeft _ _ _ q746 _ q865)
   have q868 := HeckeWeil.Money.payLeaf 8192 16683 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q869 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 167116800000 q502) _ q868
   have q870 := HeckeWeil.Money.payLeft _ _ _ q734 _ (HeckeWeil.Money.payLeft _ _ _ q855 _ q869)
   have q876 := fun (q714 : q506 = -q507) (q715 : q509 = HeckeWeil.Money.scale 20400000 q502) (q716 : q511 = -q509) (q717 : q514 = -q515) (q718 : q517 = HeckeWeil.Money.scale 20000000 q502) (q719 : q518 = HeckeWeil.Money.scale 2000 q502)
     (q720 : q521 = q523) (q721 : q522 = q515 + Real.log j) (q722 : q527 = q529) (q723 : q528 = q531) (q724 : q530 = q532) (q725 : q533 = q534) (q726 : Real.log j ≤ q527) (q727 : q507 ≤ q518) (q728 : q533 < q521) (q729 : 0 ≤ Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) => have q751 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q747) q750 (HeckeWeil.Money.flipEq _ _ q714) :); have q758 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q756
     (HeckeWeil.Money.payLeft _ _ _ q746 _ q757) (HeckeWeil.Money.flipEq _ _ q715) :); have q765 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q746 _ q761) q764 (HeckeWeil.Money.weakenEq _ _ q716) :);
     have q772 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q767 (HeckeWeil.Money.payNeg _ _ _ _ q771) (HeckeWeil.Money.weakenEq _ _ q717) :); have q773 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q751 q758)
     (HeckeWeil.Money.stepLL _ _ _ q765 q772) :); have q783 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q776 _ q774) q782 (HeckeWeil.Money.weakenEq _ _ q718) :);
     have q796 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q785 q795 (HeckeWeil.Money.weakenEq _ _ q719) :); have q807 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q794 _ q798)
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q804 q806) (HeckeWeil.Money.weakenEq _ _ q720) :); have q812 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q806 q811 (@HeckeWeil.Money.weakenEq q522 _ q721) :); have q813 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q783 q796) (HeckeWeil.Money.stepLL _ _ _ q807 q812) :); have q829 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q818 q828 (HeckeWeil.Money.weakenEq _ _ q722) :); have q835 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q827 _ q824) q834 (HeckeWeil.Money.weakenEq _ _ q723) :); have q842 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q827 _ q833) q841 (HeckeWeil.Money.weakenEq _ _ q724) :);
     have q846 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q843 (HeckeWeil.Money.payLeft _ _ _ q840 _ q845) (HeckeWeil.Money.flipEq _ _ q725) :); have q847 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q829 q835)
     (HeckeWeil.Money.stepLL _ _ _ q842 q846) :); have q852 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q851 _ q849) (@HeckeWeil.Money.payRight 8192 _ _ q851 q527 (@HeckeWeil.Money.payRight 8192 q839 _ _ q527
     (@HeckeWeil.Money.payRight 8192 q821 q789 q741 q527 (HeckeWeil.Money.payRight _ _ _ q742 _ q814)))) q726 :); have q858 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 8192 _ q851 _ q507
     (@HeckeWeil.Money.payLeft 8192 _ q844 q850 q507 (@HeckeWeil.Money.payRight 8192 _ _ q825 q507 q735))) q857 q727 :); have q871 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 16683 _)
     (HeckeWeil.Money.payLeft _ _ _ q746 _ q870) q729 :); have q875 := (fun (q730 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) < HeckeWeil.Money.scale 131072 q502) => have q867 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q746 _ q862) q866 q730 :); have q872 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q860 q861 q728) (HeckeWeil.Money.stepTL _ _ _ q867 q871) :);
     have q873 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q852 q858) q872 :); have q874 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q773 q813) (HeckeWeil.Money.stepLT _ _ _ q847 q873) :);
     (HeckeWeil.Money.crash _ q874 :) :); (HeckeWeil.Money.refuteLt _ _ q875 :)
   have q877 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q5 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
     (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q5 99))
   have q878 := HeckeWeil.Money.Translate.r_le _ _ _ _ q877 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q879 := HeckeWeil.Money.Translate.yes _ _ q878 (@And.left _ _ (@ParamV.P_bounds u))
   have q880 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q243) q879
   have q881 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.A
   have q882 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 1999)
   have q883 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 1999
   have q884 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ q881 (HeckeWeil.Money.NormLemma.tr _ _ _ q882 q883)
   have q885 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q481) q884
   have q886 := HeckeWeil.Money.Translate.yes _ _ q885 (ParamV.cap_real u)
   have q887 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 2000 q880) (HeckeWeil.Money.flipEq _ _ q886)
   have q888 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q481) q887
   have q894 := fun (q889 : 0 < q524) (q890 : 0 ≤ q516) => have q893 := (fun (q891 : q8 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q890 q891) q889 :); (HeckeWeil.Money.refuteLe _ _ q893 :)
   have q900 := fun (q895 : 0 < q525) (q896 : 0 ≤ q513) => have q899 := (fun (q897 : q524 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q896 q897) q895 :); (HeckeWeil.Money.refuteLe _ _ q899 :)
   have q905 := fun (q901 : 0 < q526) => have q904 := (fun (q902 : q525 ≤ 0) => have q903 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q525) q902 :); (HeckeWeil.Money.absurdLe _ _ q903 q901 :) :);
     (HeckeWeil.Money.refuteLe _ _ q904 :)
   have q911 := fun (q906 : 0 < q519) (q907 : 0 ≤ q512) => have q910 := (fun (q908 : j ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q907 q908) q906 :); (HeckeWeil.Money.refuteLe _ _ q910 :)
   have q917 := fun (q912 : 0 < q520) (q913 : 0 ≤ q510) => have q916 := (fun (q914 : q519 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q913 q914) q912 :); (HeckeWeil.Money.refuteLe _ _ q916 :)
   have q918 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q481)
   have q919 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q481) q918
   have q920 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q480) (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q921 := HeckeWeil.Money.NormLemma.tr _ _ _ q920 (HeckeWeil.Money.NormLemma.rpnat q480 1)
   have q922 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q480 2) q921
   have q923 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) (Param.C + 200 * Param.A)
   have q924 := HeckeWeil.Money.Translate.nadd Param.C (200 * Param.A)
   have q925 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 199) (HeckeWeil.Money.NormLemma.qp_nat 1999)
   have q926 := HeckeWeil.Money.NormLemma.qp_mul 199 0 1999 0 399999 0 rfl
   have q927 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 200 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 200 Param.A) (HeckeWeil.Money.NormLemma.tr _ _ _ q925 q926)
   have q928 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 19999999) q927
   have q929 := HeckeWeil.Money.NormLemma.qp_add 19999999 0 399999 0 20399999 0 rfl
   have q930 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 20000000 + Nat.cast (200 * Param.A)) _ q924 (HeckeWeil.Money.NormLemma.tr _ _ _ q928 q929)
   have q931 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) q930
   have q932 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 20399999
   have q933 := HeckeWeil.Money.NormLemma.tr _ _ _ q923 (HeckeWeil.Money.NormLemma.tr _ _ _ q931 q932)
   have q934 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q922 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q933)
   have q935 := HeckeWeil.Money.NormLemma.tr _ _ _ q934 (HeckeWeil.Money.NormLemma.ticomm q512 q510)
   have q936 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) q935
   have q937 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr j) q936
   have q938 := HeckeWeil.Money.NormLemma.tr _ _ _ q937 (@HeckeWeil.Money.NormLemma.tr _ _ q520 (@HeckeWeil.Money.NormLemma.ticomm j _) (@HeckeWeil.Money.NormLemma.tiass q510 q512 j))
   have q939 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv s q481) (HeckeWeil.Money.NormLemma.ticomm s q505)
   have q940 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr n) q939
   have q941 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.ticomm n (q505 * s)) (HeckeWeil.Money.NormLemma.tiass q505 s n)
   have q942 := HeckeWeil.Money.Translate.r_le _ _ _ _ q938 (HeckeWeil.Money.NormLemma.tr _ _ _ q940 q941)
   have q945 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q508) (HeckeWeil.Money.DB.evenNN (ParamV.P u) 10200000)
   have q947 := HeckeWeil.Money.Translate.rdiv (s * ParamV.P u ^ Param.C :) (q480 ^ 2 :)
   have q948 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.C
   have q949 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 19999999)
   have q950 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 19999999
   have q951 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 20000000)))) _ q948 (HeckeWeil.Money.NormLemma.tr _ _ _ q949 q950)
   have q952 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) q951
   have q953 := HeckeWeil.Money.NormLemma.tr _ _ _ q952 (HeckeWeil.Money.NormLemma.ticomm s q516)
   have q954 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q953 (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q922)
   have q955 := HeckeWeil.Money.NormLemma.tr _ _ _ q954 (HeckeWeil.Money.NormLemma.ticomm (q516 * s) q513)
   have q956 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr n) (HeckeWeil.Money.NormLemma.tr _ _ _ q947 q955)
   have q957 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm n _) (@HeckeWeil.Money.NormLemma.tr _ _ q525 (@HeckeWeil.Money.NormLemma.tiass q513 _ n) (@HeckeWeil.Money.NormLemma.co₂ _ q513 q513 _ q524
     (@HeckeWeil.Money.NormLemma.rr q513) (@HeckeWeil.Money.NormLemma.tiass q516 s n)))
   have q958 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q956 q957)
   have q959 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr j) q958
   have q961 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q512) (HeckeWeil.Money.DB.evenNN q480 1)
   have q967 := HeckeWeil.Money.DB.logPosLe _ _ q887 (HeckeWeil.Money.weakenEq _ _ q886)
   have q970 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q243) q879
   have q971 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q978 := fun (q476 : Fin (ParamV.cap u)) (q477 : i = some q476) => have q976 := (fun (q478 : j ≤ 2 * (n * ParamV.jScale u s (some q476))) => have q974 := (fun
     (q479 : (¬j * (q480 ^ 2 / ParamV.P u ^ (Param.C + 200 * Param.A)) ≤ n * (s / q481) :)) => have q943 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q942 q479) :); have q944 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.DB.mulNN _ _ q919 q147) q943 :); have q946 := (HeckeWeil.Money.protectCut _ q911 (HeckeWeil.Money.protectCut _ q917 q944 q945) (HeckeWeil.Money.DB.evenNN q480 1) :); have q960 := (HeckeWeil.Money.stepTL _ _ _ q946
     (HeckeWeil.Money.Translate.yes _ _ q959 q478) :); have q962 := (HeckeWeil.Money.protectCut _ q900 (HeckeWeil.Money.protectCut _ q905 q960) q961 :); have q963 := (HeckeWeil.Money.protectCut _ q894 q962 (HeckeWeil.Money.DB.evenNN
     (ParamV.P u) 10000000) :); have q964 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q888 q963) q943 :); have q965 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q888 q963) :);
     have q966 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q905 q960) :); have q968 := (HeckeWeil.Money.DB.logPosLe _ _ q946 (HeckeWeil.Money.Translate.yes _ _ q959 q478) :); have q969 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.protectCut _ q917 q944 q945) :); have q972 := (HeckeWeil.Money.protectCut _ q658 (@HeckeWeil.Money.protectCut _ q298) (HeckeWeil.Money.protectCut _ q689) (HeckeWeil.Money.protectCut _ q713)
     (HeckeWeil.Money.protectCut _ q876) q398 q964 q965 (HeckeWeil.Money.DB.mulLogP _ _ q962) q966 (HeckeWeil.Money.DB.mulLogP _ _ q960) q967 q968 q969 (HeckeWeil.Money.DB.mulLogP _ _ q944) q970 q301
     (HeckeWeil.Money.DB.rpLog _ _ _ q299 q300) q335 (@HeckeWeil.Money.stepTL _ _ q38 (@Real.exp_pos _) q334) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower (@Real.log_exp _) q971 (HeckeWeil.Money.DB.powLog (ParamV.P u) 2000)
     (HeckeWeil.Money.DB.mulScale 99 0 q19) (HeckeWeil.Money.DB.powLog q5 100) (HeckeWeil.Money.DB.powLog (ParamV.P u) 20000000) (Real.log_inv q512) (Real.log_inv q508) (HeckeWeil.Money.DB.powLog (ParamV.P u) 20400000)
     (Real.log_inv q481) :); (HeckeWeil.Money.badPair _ _ q493 (HeckeWeil.Money.protectCut _ q498 q972) :) :); (@id (j * Raw.charge u (some q476) ≤ n * shareV u s (some q476)) (byContradiction q974) :) :);
     (@Eq.ndrec (ParamV.Index u) (some q476) (fun i => j ≤ 2 * (n * ParamV.jScale u s i) → j * Raw.charge u i ≤ n * shareV u s i) q976 i (Eq.symm q477) hle :)
   exact @Option.casesOn (Fin (ParamV.cap u)) (fun t => i = t → j * Raw.charge u i ≤ n * shareV u s i) i q475 q978 rfl)

namespace WorkshopV

variable {D : ActDataV u} {s : ℝ}

variable (W : WorkshopV D s) (F : Raw.Factory D.arena) (l : LayoutV u M) (S : SwitchV D.arena M)
  (i : u.Index)

include W in
lemma js : Sized D.n (u.j D.n s i) (u.jScale s i) :=
  u.j_sized D.large W.pos i
include W in
lemma ks : Sized D.n (u.k D.n s) (s * u.L^2) :=
  u.k_sized D.large W.pos

include W in
lemma coarse (c : ℝ) :
    ((u.j D.n s i : ℝˢ) + u.k D.n s) * std c ≼ (D.n : ℝˢ) := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Hy ℝ) := hnatCast (ParamV.j u D.n s i)
   let q4 : (Hy ℝ) := hnatCast (ParamV.k u D.n s)
   let q5 := q3 + q4
   let q6 := q5 * std c
   let q7 : (Hy ℝ) := hnatCast D.n
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Tropic.Step.two q10
   have q12 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q7) (Tropic.fork q10 1 (fun h => q6) fun h => Tropic.Step.one q10)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q5) fun h =>
     std c) (Tropic.fork q10 5 (fun h => q4) fun h => q3)) }) 6 q3 13 rfl rfl
   have q13 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q7) (Tropic.fork q10 1 (fun h => q6) fun h => Tropic.Step.one q10)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q5) fun h =>
     std c) (Tropic.fork q10 5 (fun h => q4) fun h => q3)) }) 5 q4 13 rfl rfl
   have q14 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q7) (Tropic.fork q10 1 (fun h => q6) fun h => Tropic.Step.one q10)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q5) fun h =>
     std c) (Tropic.fork q10 5 (fun h => q4) fun h => q3)) }) 3 q5 13 rfl rfl
   have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (@Eq.refl (Hy ℝ) q5)
   have q16 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzNeg _ _ _ q15)
   have q22 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q7) (Tropic.fork q10 1 (fun h => q6) fun h => Tropic.Step.one q10)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q5) fun h =>
     std c) (Tropic.fork q10 5 (fun h => q4) fun h => q3)) }) 2 (Tropic.Step.one q10) 13 rfl rfl
   have q23 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q22)
   have q39 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q7) (Tropic.fork q10 1 (fun h => q6) fun h => Tropic.Step.one q10)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q5) fun h =>
     std c) (Tropic.fork q10 5 (fun h => q4) fun h => q3)) }) 0 q7 13 rfl rfl
   have q40 := Tropic.spot_intro q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q7) (Tropic.fork q10 1 (fun h => q6) fun h => Tropic.Step.one q10)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q5) fun h =>
     std c) (Tropic.fork q10 5 (fun h => q4) fun h => q3)) }) 1 q6 13 rfl rfl
   have q41 := Tropic.checked q10 ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q7) (Tropic.fork q10 1 (fun h => q6) fun h => Tropic.Step.one q10)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q5) fun h => std c)
     (Tropic.fork q10 5 (fun h => q4) fun h => q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
   have q43 := fun (q1 : ¬Grow 2 q6 q7) => have q20 := (fun (q18 : Tropic.Good q10 false false q5) => Tropic.Step.cmp_z q10 q11 q6 q7 q1 (Tropic.Step.prod_left q10 q5 (std c) q6 rfl q18) :); have q24 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q11 _ q23) _ (@Tropic.Mag.ofUnit q10 _ q11 _ (@Tropic.Mag.ofMul q10 _ q5 _ q14 _ _ (@Tropic.spot_intro q10 _ 4 _ 13 rfl rfl) q6 _ (@Tropic.spot_intro q10 _ 1 q6 13 rfl rfl) rfl
     (@Tropic.Step.cmp_z q10 q11 q6 q7 q1))) :); have q27 := (fun (q25 : Tropic.Good q10 false false (std c)) => Tropic.Step.cmp_z q10 q11 q6 q7 q1 (Tropic.Step.prod_right q10 q5 (std c) q6 rfl q25) :);
     have q28 := (Tropic.Mag.weak _ _ _ q11 _ _ (@Tropic.spot_intro q10 _ 4 _ 13 rfl rfl) _ _ q22 (@And.left _ _ (@trop_std c)) q27 (Tropic.Mag.rootMark q10 q11) :); have q32 := (fun (q17 : Tropic.Cmp q10 q11 q5 q3) =>
     have q21 := (Tropic.Step.cmp_link q10 q11 q3 q7 (Sized.bdd (@js u D s W i)) (Tropic.Step.cmp_link _ _ _ _ q17 q20) :); have q29 := (Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.weak q10 _ q11 q11 q5 _ q14 q3 _ q12 q17 q20
     (Tropic.Mag.rootMark q10 q11)) :); have q30 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ q11 q11 q3 _ q12 q7 _ (@Tropic.spot_intro q10 _ 0 q7 13 rfl rfl) (Sized.bdd (@js u D s W i)) (Tropic.Step.cmp_link _ _ _ _ q17 q20)
     (@Tropic.Mag.rootMark q10 q11)) _ q29 :); have q31 := (Tropic.Mag.forceOut _ _ _ q11 _ _ (@Tropic.spot_intro q10 _ 0 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 1 q6 13 rfl rfl) q1 q21 _ (Tropic.Mag.plus _ _ _ _ q24 _ q30)
     (@Tropic.checked q10 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :) :); have q35 := (fun (q8 : ¬Tropic.Cmp q10 q11 q5 q4) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 6))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q32) (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q8) :); (Tropic.Lin.finish q10
     ({ base := 13, env := Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q7) (Tropic.fork q10 1 (fun h => q6) fun h => Tropic.Step.one q10)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q5) fun h => std c) (Tropic.fork q10 5 (fun h =>
     q4) fun h => q3)) }) false q5 false (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro q10 _ 3 q5 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6))
     (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q33) 0
     (@Tropic.checked q10 _ _ 13 rfl rfl) q20 :) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q35) q20 :); have q37 := (Tropic.Step.cmp_link q10 q11 q4 q7 (Sized.bdd (@ks u D s W)) q36 :);
     have q38 := (Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.plus q10 _ q11 _ (@Tropic.Mag.weak q10 _ q11 q11 q4 _ q13 q7 _ (@Tropic.spot_intro q10 _ 0 q7 13 rfl rfl) (Sized.bdd (@ks u D s W)) q36 (Tropic.Mag.rootMark q10 q11)) _
     (@Tropic.Mag.plus q10 _ q11 _ q28 _ (@Tropic.Mag.weak q10 _ q11 q11 q5 _ q14 q4 _ q13 (byContradiction q35) q20 (Tropic.Mag.rootMark q10 q11)))) :); have q42 := (Tropic.Mag.forceOut _ _ _ q11 _ _ q39 _ _ q40 q1 q37 _ q38 q41 :);
     (Tropic.Mag.finish _ _ q42 :)
   exact byContradiction q43)

lemma both_fst : hpSub (W.both i) hpFst = W.station i := hpPair_fst _

lemma raw_pure (P a) : (W.raw F i P a).Pure := by rw [raw_mount]; exact mount_pure

lemma raw_on (P a) : OnPort (W.both i) (W.raw F i P a) := ⟨_,rfl⟩

variable {P : D.arena.Zone} (hp : (F.table i).Site P)

include hp

lemma raw_rat (a) : (W.raw F i P a).Rat D.n := by
  obtain ⟨c,hc⟩ := (F.table i).forward_tag hp a
  rw [raw_mount,mount_apply]
  apply HTag.rat _ (W.coarse i c)
  have hj := W.late i hc
  (suffices q0 : ∀ (capture : ℕ), (∀ (k : ℕ), Tag (ι := Raw.LeafV u (ParamV.lvl u i) (upDy (Nat.cast capture * ParamV.jScale u s i)) k) (Raw.Table.forward (F.table i) P a (upDy (Nat.cast capture * ParamV.jScale u s i)) k) (HAdd.hAdd
     (α := ℝ) (Nat.cast (upDy (Nat.cast capture * ParamV.jScale u s i))) (Nat.cast k) * c)) → Tag (ι := (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy
     (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (Raw.Table.forward (F.table i) P a (upDy (Nat.cast capture * ParamV.jScale u s i)) (upDy
     (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (HAdd.hAdd (α := ℝ) (Nat.cast (upDy (Nat.cast capture * ParamV.jScale u s i))) (Nat.cast (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat
     (nat_lit 2))))) * c) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      have q7 := @ActDataV.nf u D
      have q8 := @ActDataV.gal u D
      have q9 := ParamV.instNeZeroNatLvl u i
      let q12 := ParamV.j u q4 s i
      have q13 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q12
      let q17 := q12 ^ (u.dim + 1)
      let q27 := ParamV.k u q4 s
      let q32 := ProdObj (StationV u q4 s i) (ProbeV u q4 s)
      let q37 : (Hy ℝ) := hnatCast q12
      let q38 : (Hy ℝ) := hnatCast q27
      let q39 := q37 + q38
      let q48 := q39 * std c
      have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q53 := (fun (q5 : Reidx q1) (q6 : ∀ (i_1 : ShelfModel.Sample) (k : ℕ), Tag (Raw.Table.forward (F.table i) P a (upDy
        (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) k) ((Nat.cast (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) + Nat.cast k) * c)) => have q10 := (@Transfer.tr_std q5.stage Type (ParamV.Grid u (ParamV.lvl u i)) :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (ParamV.Grid u (ParamV.lvl u i))) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q5.stage) q10 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
        (ParamV.jScale u s i)) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i_1 => upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q5.stage) q15 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i_1 => upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q5.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q16) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin q17) _ (fun i_1 =>
        Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q5.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin q12) _
        (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i))) q20 (@Transfer.Prog.rep_readType _ _ _ _ _ q16) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HPadV u.dim q12) _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
        (q5.run i_1)) * ParamV.jScale u s i)) :) q11 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
        (StationV u q4 s i) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) :)
        (@Transfer.Prog.models_empty q5.stage) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q14 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q27 _ (fun i => upDy
        (Nat.cast (q2 (q5.run i)) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q5.stage) q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (ProbeV u q4 s) _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run i)) * (s * ParamV.L u ^ 2))) :) q25 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q32 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
        (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q5.stage) q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ D.n _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawMat._proof_1 u D s F i P a) _ q34 :);
        have q36 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ↥D.K) (HMatrix q32 q32 ↥D.K) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q32)
        (rawMat F i P a) ((fun i_1 => ⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i))) × Fin (upDy
        (Nat.cast (q2 (q5.run i_1)) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × Type)) :) (fun i_1 => Raw.Table.forward (F.table i) P a (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) (upDy (Nat.cast (q2
        (q5.run i_1)) * (s * ParamV.L u ^ 2))) :) q33 q35 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q12) _ q16 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q37 _
        (fun i_1 => Nat.cast (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i))) (@Transfer.Prog.models_empty q5.stage) q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q27) _ q28 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q38 _ ((fun i => Nat.cast (upDy (Nat.cast (q2 (q5.run i)) * (s * ParamV.L u ^ 2))) : (ShelfModel.Sample → ℝ)) :) q41 q42 :);
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q37 q38) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q39 _ ((fun i_1 => Nat.cast (upDy (Nat.cast (q2
        (q5.run i_1)) * ParamV.jScale u s i)) + Nat.cast (upDy (Nat.cast (q2 (q5.run i_1)) * (s * ParamV.L u ^ 2))) : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q5.stage) q44 :); have q46 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (std c) _ (fun i => c) q45 (@Transfer.tr_std q5.stage ℝ c) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q39 (std c)) _ q46 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q48 _ (fun i_1 => (Nat.cast (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) + Nat.cast (upDy (Nat.cast (q2
        (q5.run i_1)) * (s * ParamV.L u ^ 2)))) * c :) q36 q47 :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => Tag ρ.1.2 ρ.2) _ _ q49 :); have q52 := (Transfer.finish (HTag (A := q32) (rawMat F i P a) q48) _ q50 (fun
        (q51 : ShelfModel.Sample) => q0 _ (q6 q51)) :); (Transfer.doneBase q5.stage _ q52 :) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (k : ℕ), Tag (Raw.Table.forward (F.table i) P a (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)) k) ((Nat.cast (upDy
        (Nat.cast ρ.2 * ParamV.jScale u s i)) + Nat.cast k) * c)) _ _ q54 :); (Transfer.dischargeProof _ _ _ hj _ q55 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q56 :)
      exact Transfer.doneClose _ _ q58); clear hj; intro capture hj)
  exact hj _

lemma term_rat (a) : (W.term F l S i P a).Rat D.n :=
  ((W.bend_inv_good l S i).rat.mul (W.raw_rat F i hp a)).mul (W.bend_good l S i).rat

omit hp in
def shaft (P : D.arena.Zone) :
    HMatrix (StationV u D.n s i) (StationV u D.n s i) D.K :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u (ParamV.lvl u i) (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i))) (CoordV u (ParamV.lvl u i) (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i))) ↥D.K) (fun ρ =>
    Raw.Table.stem (F.table i) P (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) (HMatrix (StationV u D.n s i)
    (StationV u D.n s i) ↥D.K) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := D.n
       let q8 := ParamV.j u q4 s i
       have q9 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q8
       let q13 := q8 ^ (u.dim + 1)
       let q21 := StationV u q4 s i
       have q25 := @ActDataV.nf u D
       have q26 := @ActDataV.gal u D
       have q27 := ParamV.instNeZeroNatLvl u i
       have q31 := fun (q1 : ShelfModel.Stage) => have q6 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (ParamV.Grid u
         (ParamV.lvl u i))) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q1) q6 :); have q29 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
         (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q1) q11 :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q12) :);
         have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin q13) _ (fun i_1 => Fin (upDy (Nat.cast
         (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin q8) _ (fun i_1 => Fin (upDy (Nat.cast
         (q2 i_1) * ParamV.jScale u s i))) q16 (@Transfer.Prog.rep_readType q1 _ _ _ _ q12) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (HPadV u.dim q8) _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)) :) q7 q18 :);
         have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q21 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
         (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty q1) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ q21 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)) :) q22 q20 :);
         have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q23 :); have q28 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u (ParamV.lvl u i) (upDy
         (Nat.cast ρ.2 * ParamV.jScale u s i))) (CoordV u (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) ↥D.K) (fun ρ => Raw.Table.stem (F.table i) P (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)))
         (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) (HMatrix q21 q21 ↥D.K) (fun i => ⟨PUnit.unit, q2 i⟩) q5 q24 :); (Transfer.doneBase q1 _ q28 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :)
       exact Transfer.doneClose _ _ q31))

lemma raw_center :
    W.raw F i P (F.quiet i) = mount D.script (W.station i) (shaft F i P) := by
  have e : rawMat (s := s) F i P (F.quiet i) = hpInflate hpFst (shaft F i P) := by
    have hj := W.late i (F.table i).runs
    (suffices q0 : ∀ (capture : ℕ), Raw.Table.Running (F.table i) (upDy (Nat.cast capture * ParamV.jScale u s i)) → Eq (α := Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat
       (nat_lit 1))) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K)
       (Raw.Table.forward (F.table i) P (Raw.Factory.quiet F i) (upDy (Nat.cast capture * ParamV.jScale u s i)) (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (Port.infM Port.fst (Raw.Table.stem (F.table i) P (upDy
       (Nat.cast capture * ParamV.jScale u s i)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := D.n
        have q7 := @ActDataV.nf u D
        have q8 := @ActDataV.gal u D
        have q9 := ParamV.instNeZeroNatLvl u i
        have q10 := @rawMat._proof_1 u D s F i P (Raw.Factory.quiet F i)
        let q12 := StationV u q4 s i
        let q13 := ProbeV u q4 s
        let q14 := ProdObj q12 q13
        have q15 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
        have q16 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q15)
        have q17 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q16
        have q18 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q17
        have q19 := @hpInflate._proof_1 q14 q12 ↥D.K (ZeroMemClass.zero D.K) hpFst (shaft F i P)
        let q21 := GermKit.U.standard Type
        let q23 := ParamV.j u q4 s i
        have q24 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q23
        let q28 := q23 ^ (u.dim + 1)
        let q31 := HFin q28
        let q35 := HPadV u.dim q23
        let q69 := HMatrix q12 q12 ↥D.K
        have q73 := fun (q48 : ShelfModel.Stage) => have q52 := (@Transfer.tr_std q48 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ (fixed (ParamV.Grid u (ParamV.lvl u i))) _
          (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q48) q52 :); have q71 := (fun (q49 : ShelfModel.Sample → ℕ) (q50 : Rep q48 q4 q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ D.n _ q49 (@Transfer.Prog.models_empty q48) q50 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ q24 _ (@Transfer.Prog.models_push q48 (PUnit.{1}) _ _ _ q23 _ _ (@Transfer.Prog.models_empty q48)
          (@Transfer.Prog.rep_read q48 _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ (@Transfer.Prog.models_push q48 (PUnit.{1}) _ _ _ q4 _ q49 (@Transfer.Prog.models_empty q48) q50))) :); have q55 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i_1 => upDy (Nat.cast (q49 i_1) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q48) q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q55 :);
          have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q31 _ (fun i_1 => Fin (upDy (Nat.cast (q49 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q48) q56 :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q49 (@Transfer.Prog.models_empty q48) q50 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q58 :);
          have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i_1 => upDy (Nat.cast (q49 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q48) q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ (HFin q23) _ (fun i_1 => Fin (upDy (Nat.cast (q49 i_1) * ParamV.jScale u s i))) q57 q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q35 _ (fun i_1 => Fin (upDy (Nat.cast (q49 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
          (q49 i_1) * ParamV.jScale u s i)) :) q53 q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q12 _ (fun i_1 => ParamV.Grid u
          (ParamV.lvl u i) × Fin (upDy (Nat.cast (q49 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q49 i_1) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty q48) q65 :); have q67 := (Transfer.Prog.models_push _
          (fun ρ => Type) q21 _ q12 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q49 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q49 i_1) * ParamV.jScale u s i)) :) q66 q65 :);
          have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q67 :); have q70 := (@Transfer.Prog.fits q48 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u (ParamV.lvl u i) (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s i))) (CoordV u (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) ↥D.K) (fun ρ => Raw.Table.stem (F.table i) P (upDy (Nat.cast ρ.2 * ParamV.jScale u s i)))
          (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) q69 (fun i => ⟨PUnit.unit, q49 i⟩) q51 q68 :); (Transfer.doneBase q48 _ q70 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 Type ℕ) q71 :)
        have q83 := fun (q1 : ShelfModel.Stage) => have q81 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q79 := (fun (q5 : Reidx q1) (q6 : ∀ (i_1 : ShelfModel.Sample), Raw.Table.Running (F.table i) (upDy (Nat.cast (q2
          (q5.run i_1)) * ParamV.jScale u s i))) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
          have q20 := (@Transfer.tr_std q5.stage Type (ParamV.Grid u (ParamV.lvl u i)) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ (fixed (ParamV.Grid u (ParamV.lvl u i))) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i))
          (@Transfer.Prog.models_empty q5.stage) q20 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
          have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i_1 => upDy (Nat.cast (q2
          (q5.run i_1)) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q5.stage) q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i_1 => upDy (Nat.cast (q2
          (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q5.stage) (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q27) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q31 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q5.stage) q30 :);
          have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ (HFin q23) _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i))) q32 (@Transfer.Prog.rep_readType _ _ _ _ _ q27) :);
          have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q35 _ (fun i_1 => Fin (upDy (Nat.cast (q2
          (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) :) q22 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :);
          have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q12 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
          (q5.run i_1)) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty q5.stage) q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q25 :); have q40 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (ParamV.k u q4 s) _ (fun i => upDy (Nat.cast (q2 (q5.run i)) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q5.stage) q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q13 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run i)) * (s * ParamV.L u ^ 2))) :) q38 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q14 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q5.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q21 _ q12 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) :) q44 q37 :);
          have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpFst._proof_1 q12 q13) _ q42 :); have q47 := (@Transfer.Prog.models_push q5.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q14 q12) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q21 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q21 Transfer.Prog.empty q14) q12) hpFst ((fun i_1 => ⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2
          (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * (s * ParamV.L u ^ 2)))⟩, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
          (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => Port.fst) q45 q46 :);
          have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ q11 :); have q75 := (@Transfer.Prog.models_push q5.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ =>
          Matrix ρ.1.2 ρ.1.2 ↥D.K) q69 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q14 q12) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q21 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q21 Transfer.Prog.empty q14) q12) hpFst) (shaft F i P) ((fun i_1 => ⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
          (q5.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * (s * ParamV.L u ^ 2)))⟩, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i))⟩, Port.fst⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2)) :) (fun i_1 => Raw.Table.stem (F.table i) P (upDy (Nat.cast (q2
          (q5.run i_1)) * ParamV.jScale u s i))) q47 q74 :); have q76 := (Transfer.tr_eq _ _ (rawMat F i P (Raw.Factory.quiet F i)) (hpInflate hpFst (shaft F i P)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q11)
          (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q75) :); have q78 := (Transfer.finish _ _ q76 (fun (q77 : ShelfModel.Sample) => q0 _ (q6 q77)) :); (Transfer.doneBase q5.stage _ q78 :) :); (Transfer.dischargeProof _ _ _ hj _
          (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q81 :)
        exact Transfer.doneClose _ _ q83); clear hj; intro capture hj)
    ext x y : 2
    rw [Raw.Factory.quiet,hj.forward_still hp,Port.infM,Port.vary,Matrix.of_apply]
    rcases x with ⟨_,_⟩; rcases y with ⟨_,_⟩; simp [Port.Fiber,Port.fst]
  rw [raw_mount,e,
    mount_apply, ← Op.inflate_ofMatrix, ← Op.inflate_subport, both_fst,mount_apply]

lemma raw_station : OnPort (W.station i) (W.raw F i P (F.quiet i)) := by
  rw [W.raw_center F i hp]; exact mount_on

omit hp

lemma term_zero : W.term F l S i 0 (F.quiet i) = 1 := by
  have H : shaft (s := s) F i 0 = 1 := by
    have hj := W.late i (F.table i).runs
    (suffices q0 : ∀ (capture : ℕ), Raw.Table.Running (F.table i) (upDy (Nat.cast capture * ParamV.jScale u s i)) → Raw.Table.stem (F.table i) 0 (upDy (Nat.cast capture * ParamV.jScale u s i)) = 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := D.n
        have q7 := @ActDataV.nf u D
        have q8 := @ActDataV.gal u D
        have q9 := ParamV.instNeZeroNatLvl u i
        let q15 := GermKit.U.standard Type
        let q16 := fixed (ParamV.Grid u (ParamV.lvl u i))
        let q18 := ParamV.j u q4 s i
        have q19 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q18
        let q23 := q18 ^ (u.dim + 1)
        let q26 := HFin q23
        let q28 := HFin q18
        let q31 := HPadV u.dim q18
        let q34 := StationV u q4 s i
        have q41 := fun (q10 : ShelfModel.Stage) => have q14 := (@Transfer.tr_std q10 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i))
          (@Transfer.Prog.models_empty q10) q14 :); have q39 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q10 q4 q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q11
          (@Transfer.Prog.models_empty q10) q12 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4
          (ParamV.jScale u s i)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i_1 => upDy (Nat.cast (q11 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q10) q21 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i_1 => upDy (Nat.cast (q11 i_1) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q10)
          (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q22) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q26 _ (fun i_1 => Fin (upDy (Nat.cast
          (q11 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q10) q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q28 _ (fun i_1 => Fin (upDy (Nat.cast
          (q11 i_1) * ParamV.jScale u s i))) q27 (@Transfer.Prog.rep_readType q10 _ _ _ _ q22) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q15 _ q31 _ (fun i_1 => Fin (upDy (Nat.cast (q11 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q11 i_1) * ParamV.jScale u s i)) :) q17 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q34 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q11 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
          (q11 i_1) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty q10) q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q34 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast
          (q11 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q11 i_1) * ParamV.jScale u s i)) :) q35 q33 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q36 :);
          have q38 := (@Transfer.Prog.fits q10 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) (CoordV u (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) ↥D.K)
          (fun ρ => Raw.Table.stem (F.table i) 0 (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) (HMatrix q34 q34 ↥D.K) (fun i => ⟨PUnit.unit, q11 i⟩) q13 q37 :);
          (Transfer.doneBase q10 _ q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℕ) q39 :)
        have q44 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
        have q45 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q44)
        have q46 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q45
        have q47 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q46
        have q48 := @SubsemiringClass.addSubmonoidWithOneClass _ _ _ _ q45
        have q49 := @AddSubmonoidWithOneClass.toOneMemClass _ _ _ _ q48
        have q50 := @HMatrix.instOneElOfZero._proof_1 q34 ↥D.K instHIdxProdObj (ZeroMemClass.zero D.K) (OneMemClass.one D.K)
        have q64 := @instHIdxProdObj._proof_2 q16 q31 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u (ParamV.lvl u i))) instHIdxProdObj
        have q65 := @instHIdxFixedOfFintypeOfDecidableEq._proof_2 (ParamV.Grid u (ParamV.lvl u i)) (fun a b => Subtype.instDecidableEq a b)
        have q68 := @instHIdxProdObj._proof_2 q26 q28 (instHIdxHFin q23) (instHIdxHFin q18)
        have q82 := fun (q1 : ShelfModel.Stage) => have q80 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q78 := (fun (q5 : Reidx q1) (q6 : ∀ (i_1 : ShelfModel.Sample), Raw.Table.Running (F.table i) (upDy (Nat.cast (q2
          (q5.run i_1)) * ParamV.jScale u s i))) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
          have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q42 :); have q51 := (@Transfer.tr_std q5.stage Type (ParamV.Grid u (ParamV.lvl u i)) :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q15 _ q16 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q5.stage) q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ q19 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q18 _ _
          (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q5.stage)
          (Rep.reidx q3 q5)))) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i_1 => upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q5.stage) q53 :);
          have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q26 _ (fun i_1 => Fin (upDy (Nat.cast (q2
          (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q5.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i_1 => upDy (Nat.cast (q2
          (q5.run i_1)) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
          (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5))) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q28 _ (fun i_1 => Fin (upDy
          (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i))) q56 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q31 _ (fun i_1 => Fin
          (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i)) :) q52 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :);
          have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q34 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
          (q5.run i_1)) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty q5.stage) q62 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ q65 _ (@Transfer.Prog.models_empty q5.stage) :); have q67 := (Transfer.Prog.models_push _
          (fun ρ => DecidableEq ρ.1.2) (DecEqObj q16) _ idxDec _ (fun i_1 => inferInstance) q61 q66 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 q23) _ q54 :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
          DecidableEq ρ.1.2) (DecEqObj q26) _ idxDec _ (fun i_1 => inferInstance) q59 q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_2 q18) _ q57 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
          DecidableEq ρ.1.2) (DecEqObj q28) _ idxDec _ (fun i_1 => inferInstance) q70 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj q31) _ idxDec _ (fun i_1 => inferInstance) q67
          (Transfer.Prog.rep_read _ _ _ _ _ q68 _ q72) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj q34) _ idxDec _ (fun i_1 => inferInstance) q63 (Transfer.Prog.rep_read _ _ _ _ _ q64 _ q73) :);
          have q75 := (Transfer.tr_eq _ _ (shaft F i 0) _ _ _ q43 (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q74) :); have q77 := (Transfer.finish _ _ q75 (fun (q76 : ShelfModel.Sample) => q0 _ (q6 q76)) :);
          (Transfer.doneBase q5.stage _ q77 :) :); (Transfer.dischargeProof _ _ _ hj _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q78 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q80 :)
        exact Transfer.doneClose _ _ q82); clear hj; intro capture hj)
    exact hj.stem_zero
  rw [term,W.raw_center F i (F.table i).zero,H,map_one,mul_one]
  exact Ring.inverse_mul_cancel _ (W.bend_unit ..)

lemma raw_clears (σ : D.script.Br) :
    Clears D.n (shareV u s i) (W.raw F i (S.z i σ) (F.quiet i)) := by
  have hz := F.site_z S i σ
  rw [W.raw_center F i hz,mount_apply]
  apply HTag.clears
  have hj := W.late i (F.table i).runs
  have he := (W.js i).upper
  (suffices q0 : ∀ (capture : ℕ), Raw.Table.Running (F.table i) (upDy (Nat.cast capture * ParamV.jScale u s i)) → Nat.cast (upDy (Nat.cast capture * ParamV.jScale u s i)) ≤ Nat.cast
     (nat_lit 2) * (Nat.cast capture * ParamV.jScale u s i) → Tag (ι := ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy
     (Nat.cast capture * ParamV.jScale u s i))) (Raw.Table.stem (F.table i) (S.z i σ) (upDy (Nat.cast capture * ParamV.jScale u s i))) (Nat.cast capture * shareV u s i) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      have q7 := @ActDataV.nf u D
      have q8 := @ActDataV.gal u D
      have q9 := ParamV.instNeZeroNatLvl u i
      let q10 := ParamV.jScale u s i
      let q11 := ParamV.j u q4 s i
      let q16 := fixed ℝ
      have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q19 : (Hy ℝ) := hnatCast q4
      let q20 := q19 * std q10
      let q33 := GermKit.U.standard Type
      have q35 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q11
      let q37 := q11 ^ (u.dim + 1)
      let q40 := HFin q37
      let q44 := HPadV u.dim q11
      let q47 := StationV u q4 s i
      let q70 := HMatrix q47 q47 ↥D.K
      have q74 := fun (q49 : ShelfModel.Stage) => have q53 := (@Transfer.tr_std q49 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q33 _ (fixed (ParamV.Grid u (ParamV.lvl u i))) _
        (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q49) q53 :); have q72 := (fun (q50 : ShelfModel.Sample → ℕ) (q51 : Rep q49 q4 q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ D.n _ q50 (@Transfer.Prog.models_empty q49) q51 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ q35 _ (@Transfer.Prog.models_push q49 (PUnit.{1}) _ _ _ q11 _ _ (@Transfer.Prog.models_empty q49)
        (@Transfer.Prog.rep_read q49 _ _ _ _ _ (dyLen._proof_1 q4 q10) _ (@Transfer.Prog.models_push q49 (PUnit.{1}) _ _ _ q4 _ q50 (@Transfer.Prog.models_empty q49) q51))) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q37 _ (fun i => upDy (Nat.cast (q50 i) * q10) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q49) q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _
        (fun ρ => Type) q33 _ q40 _ (fun i => Fin (upDy (Nat.cast (q50 i) * q10) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q49) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q50
        (@Transfer.Prog.models_empty q49) q51 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 q10) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => upDy (Nat.cast
        (q50 i) * q10)) (@Transfer.Prog.models_empty q49) q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q33 _ (HFin q11) _ (fun i => Fin (upDy
        (Nat.cast (q50 i) * q10))) q58 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q33 _ q44 _ (fun i => Fin (upDy (Nat.cast
        (q50 i) * q10) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q50 i) * q10)) :) q54 q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q33 _ q47 _
        (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q50 i_1) * q10) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q50 i_1) * q10)) :) (@Transfer.Prog.models_empty q49) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q33 _ q47 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q50 i_1) * q10) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q50 i_1) * q10)) :) q67 q66 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q68 :); have q71 := (@Transfer.Prog.fits q49 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * q10))) (CoordV u (ParamV.lvl u i) (upDy (Nat.cast ρ.2 * q10))) ↥D.K)
        (fun ρ => Raw.Table.stem (F.table i) (S.z i σ) (upDy (Nat.cast ρ.2 * q10))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) q70 (fun i => ⟨PUnit.unit, q50 i⟩) q52 q69 :);
        (Transfer.doneBase q49 _ q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 Type ℕ) q72 :)
      have q78 := @instMulHy._proof_1 ℝ Real.instMul q19 (std (shareV u s i))
      let q81 := q19 * std (shareV u s i)
      have q92 := fun (q1 : ShelfModel.Stage) => have q90 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q88 := (fun (q5 : Reidx q1) (q6 : ∀ (i_1 : ShelfModel.Sample), Raw.Table.Running (F.table i) (upDy (Nat.cast (q2
        (q5.run i_1)) * q10))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
        (dyLen._proof_1 q4 q10) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => upDy (Nat.cast (q2 (q5.run i)) * q10)) (@Transfer.Prog.models_empty q5.stage) q13 :);
        have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q11) _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (hnatCast q11) _ (fun i => Nat.cast (upDy (Nat.cast (q2
        (q5.run i)) * q10))) (@Transfer.Prog.models_empty q5.stage) q15 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage ℝ
        (Nat.cast 2)) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q12 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q19 _ (fun i => Nat.cast (q2 (q5.run i)))
        (@Transfer.Prog.models_empty q5.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (std q10) _ (fun i => q10) q23 (@Transfer.tr_std q5.stage ℝ q10) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q19 (std q10)) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q20 _ (fun i => Nat.cast (q2 (q5.run i)) * q10) q21 q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul 2 q20) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (2 * q20) _ (fun i => Nat.cast 2 * (Nat.cast (q2 (q5.run i)) * q10)) q17 q27 :);
        have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q28 :); have q87 := (fun (q30 : Reidx q5.stage) (q31 : ∀ (i : ShelfModel.Sample), Nat.cast (upDy (Nat.cast (q2 (q5.run
        (q30.run i))) * q10)) ≤ Nat.cast 2 * (Nat.cast (q2 (q5.run (q30.run i))) * q10)) => have q32 := (@Transfer.tr_std q30.stage Type (ParamV.Grid u (ParamV.lvl u i)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q33 _
        (fixed (ParamV.Grid u (ParamV.lvl u i))) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q30.stage) q32 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => upDy (Nat.cast
        (q2 (q5.run (q30.run i))) * q10)) (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 q10) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q30.stage)
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q5) q30))) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q37 _ (fun i => upDy (Nat.cast (q2 (q5.run (q30.run i))) * q10) ^ (u.dim + 1) :)
        (@Transfer.Prog.models_empty q30.stage) (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q36) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q33 _ q40 _
        (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q30.run i))) * q10) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q30.stage) q39 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q33 _ (HFin q11) _ (fun i => Fin (upDy
        (Nat.cast (q2 (q5.run (q30.run i))) * q10))) q41 (@Transfer.Prog.rep_readType _ _ _ _ _ q36) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q33 _ q44 _ (fun i => Fin (upDy (Nat.cast (q2 (q5.run (q30.run i))) * q10) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q30.run i))) * q10)) :) q34 q43 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q33 _ q47 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q5.run (q30.run i_1))) * q10) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q2 (q5.run (q30.run i_1))) * q10)) :) (@Transfer.Prog.models_empty q30.stage) q46 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => q2 (q5.run (q30.run i)))
        (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q3 q5) q30) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _ q75 :); have q77 := (@Transfer.Prog.models_push q30.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ↥D.K) q70 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q33 Transfer.Prog.empty q47) (shaft F i (S.z i σ)) ((fun i_1 => ⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
        (Nat.cast (q2 (q5.run (q30.run i_1))) * q10) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q5.run (q30.run i_1))) * q10))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × Type)) :) (fun i_1 => Raw.Table.stem (F.table i) (S.z i σ) (upDy
        (Nat.cast (q2 (q5.run (q30.run i_1))) * q10))) q48 q76 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q19 _ (fun i => Nat.cast (q2 (q5.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q16 (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q3 q5) q30))) :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (std (shareV u s i)) _ (fun i_1 => shareV u s i) q79 (@Transfer.tr_std q30.stage ℝ (shareV u s i)) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q81 _
        (fun i_1 => Nat.cast (q2 (q5.run (q30.run i_1))) * shareV u s i) q77 (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q80) :); have q83 := (Transfer.Prog.tr_readProp _ (fun ρ => Tag ρ.1.2 ρ.2) _ _ q82 :); have q85 := (fun
        (q84 : ShelfModel.Sample) => q0 _ (q6 (q30.run q84)) (q31 q84) :); have q86 := (Transfer.finish (HTag (A := q47) (shaft F i (S.z i σ)) q81) _ q83 q85 :); (Transfer.doneBase q30.stage _ q86 :) :);
        (Transfer.dischargeProof _ _ _ he _ q29 q87 :) :); (Transfer.dischargeProof _ _ _ hj _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q88 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q90 :)
      exact Transfer.doneClose _ _ q92); clear hj he; intro capture hj he)
  exact (hj.stem_tag S i rfl σ).mono (charge_limit W.pos i he (Nat.cast_nonneg _))

lemma term_clears (σ : D.script.Br) :
    Clears D.n (shareV u s i) (W.term F l S i (S.z i σ) (F.quiet i)) := by
  rw [term,bend_eq,Arch.FrameV.bend_inverse]
  have H g : Clears D.n 0 ((W.hubFrame i).bend g) :=
    Clears.free (Arch.FrameV.bend_good ..) (Arch.FrameV.bend_cost ..)
  exact (((H _).mul (W.raw_clears F S i σ)).mul (H _)).mono (by simp)

end WorkshopV
end OAI.NumberTheory.ShaFiniteness.Jets
