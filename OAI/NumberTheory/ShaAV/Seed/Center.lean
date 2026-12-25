-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Stages

set_option backward.isDefEq.respectTransparency false

/-!
# Centering the marks at an auxiliary origin

On untwisting by the auxiliary origin a, the center of the torsor gives a
locally rational point of X. For an ordinary request we use one mark:
the D-fold multiple of that point. For a switch request we use the point
itself and its translate by τ.
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits

variable {X : AV} {F : Amb} {d : X.Defined F}

def anchor (T : Twist (X.auto d)) (a : X) {p : Nat.Primes} (e : Pad p) : X :=
  T.ctr e - a

variable {T : Twist (X.auto d)} {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes}
variable {K : Amb} [NumberField K] {a : X}

lemma Origin.rat_anchor (h : Origin S u p T K a) (e : Pad p) :
    X.Rat (K ⊔ padQ e) (anchor T a e) :=
  (X.auto_defined_of_le d (h.le.trans le_sup_left)).mp
    (((T.defined_ctr e).mono le_sup_right).sub_twist (h.defined.mono le_sup_left))

lemma Origin.cov_anchor (h : Origin S u p T K a)
    {g : AutC} (hg : Fixes g K) {e e' : Pad p} (he : PadIso e e' g) :
    X.act g (anchor T a e) = anchor T a e' := by
  let i : fixer F := ⟨g, hg.mono h.le⟩
  change (X.auto d).act i (T.ctr e - a) = T.ctr e' - a
  rw [← T.sub_act, T.cov e e' i he, h.defined i hg]

lemma Origin.marks_one (h : Origin S u p T K a) :
    Marks u K (ell u - u.Y) (fun e : Pad p => fun _ : Unit => u.D • anchor T a e) where
  pos := by (set_option backward.isDefEq.respectTransparency false in
             let q2 := ParamV.P u ^ 300
             let q3 := Real.log q2
             let q4 := OAI.NumberTheory.HeckeWeil.Money.scale 2552117751907038475975309555738261585920000 (Real.log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 25 q3
             let q5 := OAI.NumberTheory.HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997832134201055589051044485001592802554979287040000 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q4
             let q6 := Real.log (ParamV.P u)
             have q7 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 7500 q6
             have q8 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q7
             have q9 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
               (OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998266999999999999999999999999999999999999999999999999999998497224813403580598429607726596626504534053617664 1) _ q8
             have q10 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q5 _ q9
             let q11 : ℝ := Nat.cast u.base.t
             let q12 := q11 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
             let q13 := Real.log q12
             let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158592000000000000 q13
             let q15 := Real.log q11
             let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 2552117751907038475975309555738261585920000 q15
             let q17 := q16 + OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975 (Real.log (Real.exp
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
             let q18 := q14 + q17
             let q19 := Real.log q6
             let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 2552117751907038475975309555738261585920000 q19
             let q21 : ℝ := Nat.cast (Param.r u.base)
             let q22 := Real.log q21
             let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 2552117751907038475975309555738261585920000 (Real.log q22)
             let q24 := q20 + q23
             let q25 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q11
             let q26 := Real.log q25
             let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 2552117751907038475975309555738261585920000 q26
             let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 2552117751907038475975309555738261585920000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q27
             let q29 := q24 + q28
             let q30 := q18 + q29
             have q31 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q30 _ q10
             let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q6
             let q33 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998266999999999999999999999999999999999999999999999999999998497224813403580598429607726596626504534053617664 1 + q32
             let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998266999999999999999999999999999999999999999999999999999998497224813403580598429607726596626504534053617664 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 7500 q6)
             let q35 := q34 + q5
             have q36 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 300 (q33 + q5 + q30) (q35 + q30) q6 q31
             have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q3
             have q38 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2552117751907038475975309555738261585920000 (Real.log 1)) _ q37
             have q39 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
               (OAI.NumberTheory.HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997832134201055589051044485001592802554979287040000 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q38
             have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q33 _ q39
             have q41 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q30 _ q40
             have q42 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 300
             have q43 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q36 q41 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q42)
             let q44 := OAI.NumberTheory.HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997832134201055589051044485001592802554979287040000 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 2552117751907038475975309555738261585920000 (Real.log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 50 q3)
             have q45 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17688728138467683676984870530821891052011519999998267249999999999999999999999999999999999999999999999999998497224813403580598429607726596626504534053617664 2552117751907038475975309555738261585919999999999750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
             have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q32 _ q45
             have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q46
             have q48 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q30 _ q47
             let q49 := OAI.NumberTheory.HeckeWeil.Money.scale 17688728138467683676984870530821891052011519999998267249999999999999999999999999999999999999999999999999998497224813403580598429607726596626504534053617664 1 + q32
             let q50 := q49 + q44
             let q51 := q50 + q30
             have q52 := OAI.NumberTheory.HeckeWeil.Money.payScale 255211775190703847597530955573826158591999999999975 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q51
               (q33 + q44 + q30) 1 q48
             have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999975 255211775190703847597530955573826158591999999999975
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
             have q54 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q6) _ q53
             have q55 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
               (OAI.NumberTheory.HeckeWeil.Money.scale 17688728138467683676984870530821891052011519999998267249999999999999999999999999999999999999999999999999998497224813403580598429607726596626504534053617664 1) _ q54
             have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q55
             have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q30 _ q56
             have q58 := OAI.NumberTheory.HeckeWeil.Money.payScale 255211775190703847597530955573826158591999999999975 1 q51
               (OAI.NumberTheory.HeckeWeil.Money.scale 17688728138467683676984870530821891052011519999998267249999999999999999999999999999999999999999999999999998497224813403580598429607726596626504534053617664 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999950
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q6) + q44 + q30)
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q57
             have q59 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q52 q58 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
               (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
             have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 255211775190703847597530955573826158591999999999975 q17 _ q14 _
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 255211775190703847597530955573826158591999999999975 _ _ q16 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999975 255211775190703847597530955573826158591999999999975 _)))
             have q61 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q50 _ q60
             have q62 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q57 q61 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
             have q63 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q59 q62
             have q64 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q43 q63
             have q65 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2552117751907038475975309555738261585920000 2552117751907038475975309555738261585920000 (Real.log 1)
             have q66 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 50 q3) _ q65
             have q67 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
               (OAI.NumberTheory.HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997832134201055589051044485001592802554979287040000 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q66
             have q68 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q49 _ q67
             let q69 := q16 + OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999950 (Real.log (Real.exp
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
             let q70 := q14 + q69 + q29
             have q71 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q70 _ q68
             have q72 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ Real.log_one
             have q73 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 2552117751907038475975309555738261585920000 _) q71 q72
             let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 5104235503814076951950619111476523171840000 (Real.log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 50 q3
             let q75 := OAI.NumberTheory.HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997832134201055589051044485001592802554979287040000 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q74
             let q76 := q49 + q75
             have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q76 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 255211775190703847597530955573826158592000000000000 _ _ q29 q13
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 255211775190703847597530955573826158592000000000000 _ q14 q69 q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 255211775190703847597530955573826158592000000000000 q13)))
             let q78 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q13
             let q79 := q78 + q69
             let q80 := q76 + (q79 + q29)
             have q81 := OAI.NumberTheory.HeckeWeil.Money.payScale 2552117751907038475975309555738261585920000 100000000 q80 (q76 + q70) q13 q77
             have q82 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2552117751907038475975309555738261585920000 q69 _ q78 q15
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2552117751907038475975309555738261585920000 q16 _ _ q15
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2552117751907038475975309555738261585920000 2552117751907038475975309555738261585920000 q15)))
             have q83 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q76 _ q82
             have q84 := OAI.NumberTheory.HeckeWeil.Money.payScale 2552117751907038475975309555738261585920000 1 q80
               (q76 + (q78 + (OAI.NumberTheory.HeckeWeil.Money.scale 5104235503814076951950619111476523171840000 q15 + OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999950 (Real.log (Real.exp
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) + q29)) q15 q83
             have q85 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q11
             have q86 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q85
             have q87 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q86
             have q88 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q87
             have q89 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q81 q84 q88
             have q90 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q73 q89
             have q91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2552117751907038475975309555738261585920000 _ q28 q24 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2552117751907038475975309555738261585920000 _ _ q27 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2552117751907038475975309555738261585920000 _)))
             have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q76 _ q91
             have q93 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q92 q83
             have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2552117751907038475975309555738261585920000 2552117751907038475975309555738261585920000 q26
             have q95 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q94
             have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ q95
             have q97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ q96
             have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q76 _ q97
             have q108 := fun (q99 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
               (q100 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
               have q102 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q99 :); have q103 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q100 :); have q106 := (fun (q101 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
               have q104 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q103 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q101) :); have q105 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q102 q104 :);
               (OAI.NumberTheory.HeckeWeil.Money.crash _ q105 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q106 :)
             have q109 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q108 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
             have q110 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
             have q111 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
             have q112 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
             have q113 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
             have q114 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q113 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
             have q115 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q111 q114
             have q116 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q115 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
             have q117 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q110 q116
             have q118 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q117
             have q119 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q118 q85
             have q120 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q119 (Param.t_big u.base)
             have q121 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q120
             have q122 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q109 q121
             have q123 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q122
             have q124 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q93 q98 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q123)
             let q125 := q79 + (q24 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 5104235503814076951950619111476523171840000 q26))
             have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q125 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17688728138467683676984870530821891052011519999998267249999999999999999999999999999999999999999999999999998497222261285828691391131751287070766272467697664 _ q49 q75 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17688728138467683676984870530821891052011519999998267249999999999999999999999999999999999999999999999999998497222261285828691391131751287070766272467697664 _ _ q32 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2552117751907038475975309555738261585920000 17688728138467683676984870530821891052011519999998267249999999999999999999999999999999999999999999999999998497222261285828691391131751287070766272467697664 _)))
             let q127 := OAI.NumberTheory.HeckeWeil.Money.scale 2552117751907038475975309555738261585920000 1 + q32
             let q128 := q127 + q75 + q125
             have q129 := OAI.NumberTheory.HeckeWeil.Money.payScale 2552117751907038475975309555738261585919999999999749999999999999999999999999999999999999999999999999999999783180242574784113604260821135055658097311744 6931 q128
               (q76 + q125) 1 q126
             have q130 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q125 _
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997831802425747841136042608211350556580973117440000 q75 _ q127 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997831802425747841136042608211350556580973117440000 _ _ q74 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997832134201055589051044485001592802554979287040000 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997831802425747841136042608211350556580973117440000 _)))
             let q131 := q127 + (OAI.NumberTheory.HeckeWeil.Money.scale 51042355038140769519506191114765231718399999999994999999999999999999999999999999999999999999999999999999995663936626803430187087093212943359135952404480000 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q74) + q125
             have q132 := OAI.NumberTheory.HeckeWeil.Money.payScale 2552117751907038475975309555738261585919999999999749999999999999999999999999999999999999999999999999999999783180242574784113604260821135055658097311744 10000 q128 q131
               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q130
             have q133 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q129 q132 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
             have q134 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q124 q133
             have q135 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q90 q134
             have q136 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q64 q135
             have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997831817738454352578273464063207891010542632960000 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997832118888349077608813629149735468125409771520000
               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
             have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ q137
             have q139 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q127 _ q138
             have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q125 _ q139
             let q141 := OAI.NumberTheory.HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997831817738454352578273464063207891010542632960000 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q74
             let q142 := q127 + q141 + q125
             have q143 := OAI.NumberTheory.HeckeWeil.Money.payScale 2552117751907038475975309555738261585919999999999749999999999999999999999999999999999999999999999999999999783211888834907760881362914973546812540977152 10000 q142 q131
               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q140
             have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q125 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17691280256219590715460845840377629313597439999998266999999999999999999999999999999999999999999999999999998497224813403580598429607726596626504534053617664 q127 _ q141 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17691280256219590715460845840377629313597439999998266999999999999999999999999999999999999999999999999999998497224813403580598429607726596626504534053617664 _ _ q32 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2552117751907038475975309555738261585920000 17691280256219590715460845840377629313597439999998266999999999999999999999999999999999999999999999999999998497224813403580598429607726596626504534053617664 _)))
             let q145 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998266999999999999999999999999999999999999999999999999999998497227365521332505468083701906182242795639537664 1 + q32
             let q146 := q145 + q141
             have q147 := OAI.NumberTheory.HeckeWeil.Money.payScale 2552117751907038475975309555738261585919999999999749999999999999999999999999999999999999999999999999999999783211888834907760881362914973546812540977152 6932 q142
               (q146 + q125) 1 q144
             have q148 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q143 q147 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
             let q149 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q27
             have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q149 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2552117751907038475975309555738261585920000 q23 _ q20 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2552117751907038475975309555738261585920000 2552117751907038475975309555738261585920000 _))
             have q151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ q150
             have q152 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q146 _ q151
             have q153 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q25
             have q154 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q22
             let q156 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q11)
             have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q156) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q25)
             have q160 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q22) _ q159
             have q161 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q156
             have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q25) _ q161
             have q163 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q22) _ q162
             have q169 := fun (q155 : q156 = q25) (q157 : q156 ≤ q22) => have q164 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q160 q163 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q155) :); have q167 := (fun
               (q158 : q22 < q25) => have q165 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q156 q22 q163 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q22
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q22)) q157) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q22 q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q22
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q22)) q160 q158) :); have q166 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q164 q165 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q166 :) :);
               (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q167 :)
             have q170 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q11 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
             have q171 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
             have q172 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q170 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q171)
             have q173 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q11 q171
             have q174 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q21
             have q175 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
             have q176 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q175 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q11 q11 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q85))
             have q177 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q174 q176
             have q178 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q177 (Param.r_eq u.base)
             have q179 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q173 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q178)
             have q180 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q169 q172 q179
             have q181 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q153 _ _ _ q154 q122 q180
             have q182 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2552117751907038475975309555738261585920000 _ q125 q146 q26 q97) q152 q181
             let q183 := OAI.NumberTheory.HeckeWeil.Money.scale 5104235503814076951950619111476523171840000 (Real.log q22)
             let q184 := q20 + q183 + q149
             have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q184 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 255211775190703847597530955573826158591999999999975 q17 q69 q78 _
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 255211775190703847597530955573826158591999999999975 _ _ q16 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999975 255211775190703847597530955573826158591999999999975 _)))
             have q186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q146 _ q185
             have q187 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q146 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 255211775190703847597530955573826158591999999999975 _ _ q184 q13
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 255211775190703847597530955573826158591999999999975 q78 _ q17 q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 255211775190703847597530955573826158591999999999975 q13)))
             have q188 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q12
             let q190 : ℝ := Nat.cast u.Y
             have q193 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q190
             let q194 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q12
             have q195 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q194 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.exp
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q193
             have q196 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.exp
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q12)
             have q197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q190) _ q196
             have q205 := fun (q189 : q190 ≤ q12) (q191 : Real.exp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ q190) =>
               have q198 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q195 q197 q189 :); have q200 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q194 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q195 q191 :); have q203 := (fun (q192 : q12 < Real.exp
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) => have q199 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q197
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q194 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q192 :);
               have q201 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q199 q200 :); have q202 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q198 q201 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q202 :) :);
               (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q203 :)
             have q206 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q190
             have q207 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
             have q208 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
             have q209 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
             have q210 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
             have q211 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
             have q212 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q210 q211
             have q213 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
             have q214 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
             have q215 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q213 q214
             have q216 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q212 q215
             have q217 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q209 q216
             have q218 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q217
             have q219 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
             have q220 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q218 q219
             have q221 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q111 q220
             have q222 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
             have q223 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q221 q222
             have q224 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q208 q223
             have q225 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q207 q224
             have q226 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q85 q225
             have q227 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q206 q226
             have q228 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q227 (ParamV.y_small u)
             have q229 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q205 q228 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q190 _ q190 q118 q206) (@ParamV.y_big u))
             have q230 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ q188 (@Real.exp_pos _) q229
             have q231 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q186 q187 q230
             have q232 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q182 q231
             have q233 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q148 q232
             let q234 := OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975 q13 + q17
             have q235 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2552117751907038475975309555738261585920000 _ _ q149 q19
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2552117751907038475975309555738261585920000 _ q20 q183 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2552117751907038475975309555738261585920000 q19)))
             let q236 := OAI.NumberTheory.HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997832144409526596679198388902831025508025630720000 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q74
             let q237 := q33 + q236
             have q238 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q237 _ q235
             have q239 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17691280256219590715460845840377629313597439999998266999999999999999999999999999999999999999999999999999998497224813403580598429607726596626504534053617664 2552117751907038475975309555738261585920000 1
             have q240 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q32 _ q239
             have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q236 _ q240
             let q242 := q234 + q184
             have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q241
             have q244 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q238 q243
             have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997831817738454352578273464063207891010542632960000 326671072244100924924839623134497482997760000
               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
             have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ q245
             have q247 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q145 _ q246
             have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q247
             let q249 := q146 + q242
             have q250 := OAI.NumberTheory.HeckeWeil.Money.payScale 2552117751907038475975309555738261585920000 128 q249 (q145 + q236 + q242) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q248
             have q251 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q250
             have q252 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q244 q251
             let q253 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q19 + q183 + q149
             let q254 := q234 + q253
             have q255 := OAI.NumberTheory.HeckeWeil.Money.payScale 7500 340282366920938463463374607431768211456 (q237 + q254) q249 (q19 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q252
             let q257 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q22
             have q259 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q22
             have q264 := fun (q256 : 0 < q257) => have q262 := (fun (q258 : q22 ≤ 0) => have q260 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q259 q258 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q260 q256 :) :);
               (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q262 :)
             let q266 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q257
             let q267 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q22
             let q272 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q22
             let q273 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q25 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q156
             let q274 := q272 + q266 + q273
             have q275 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q274 (q267 + q266 + q273) q22 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q22 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q267 q266 q22
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q22)))
             have q276 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q274 (q272 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q257 + q273) q257 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q273 q257
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q266 _ q272 q257 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q257)))
             have q278 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q25
             have q279 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q156) _ q278
             have q280 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q272 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q257) _ q279
             have q281 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q156
             have q282 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q25) _ q281
             have q283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q272 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q257) _ q282
             have q293 := fun (q265 : q266 = q267) (q268 : q156 = q25) (q269 : q156 ≤ q22) (q270 : 0 < q25) => have q277 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q275 q276 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q265) :);
               have q284 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q280 q283 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q268) :); have q285 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q277 q284 :);
               have q286 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q283 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q22 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q272 q267 _ q22
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q22))) q269 :); have q291 := (fun (q271 : q257 ≤ 0) => have q287 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q273 q257 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q266 _ q267 q257 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q257)))
               (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q271 :); have q288 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q273 _ q25 q279) q270) q287 :); have q289 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q286 q288 :);
               have q290 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q285 q289 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q290 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q291 :)
             have q294 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q22
             have q295 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q293 q294 q172 q179 q122
             have q296 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q264 q295
             let q298 := Real.log (q21 ^ 100)
             let q304 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q6
             let q305 := q304 + q272
             let q306 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q298
             let q307 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q25 + (q306 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q156)
             let q308 := q304 + q267
             let q309 := q308 + q307
             have q310 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q305 + q307) q309 q22 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q22 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q272 q267 _ q22
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q22)))
             have q311 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q298
             have q312 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q156) _ q311
             have q313 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q25) _ q312
             have q314 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q313
             have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q156
             have q317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q298) _ q316
             have q318 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q25) _ q317
             have q319 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q318
             let q324 := q304 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q22
             have q325 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q25) _ q312
             have q326 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q324 _ q325
             have q327 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q22) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)
             have q328 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q25 + (q306 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q156)) _ q327
             have q330 := OAI.NumberTheory.HeckeWeil.Money.payZero 68
               (OAI.NumberTheory.HeckeWeil.Money.scale 2 q6 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q22 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q25 + (q306 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q156)))
             have q331 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q25
             have q332 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q306 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q156) _ q331
             have q333 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q6 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q22) _ q332
             have q335 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q22
             have q336 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q304 _ q335
             have q337 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q307 _ q336
             have q338 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q324 + q307) q309 q22 q337
             have q345 := fun (q297 : q298 = q267) (q299 : q156 = q25) (q300 : q156 ≤ q22) (q301 : q298 ≤ q6) (q302 : 0 < q25) => have q315 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q310 q314
               (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q297) :); have q320 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q305 q25
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 _ _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q25))) q319 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q299) :);
               have q321 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q319 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q305 _ _ q22 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q272 _ q304 q22
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q22))) q300 :); have q322 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q320 q321 :); have q323 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q315 q322 :);
               have q329 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q326 q328 q301 :); have q334 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q330 q333 q302 :); have q343 := (fun
               (q303 : q6 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q22) => have q339 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q324 _ q307 q6 q327) q338 q303 :);
               have q340 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q334 q339 :); have q341 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q329 q340 :); have q342 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q323 q341 :);
               (OAI.NumberTheory.HeckeWeil.Money.crash _ q342 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q343 :)
             have q346 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q21 100
             have q347 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q173 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q178)
             have q348 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q347
             have q349 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
             have q350 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q21 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q349 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q21 q21 _ _ q174 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q21 99))
             have q351 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
             have q352 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q350 q351
             have q353 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q352 (@And.left _ _ (@ParamV.P_bounds u))
             have q354 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q348 q353
             have q355 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q345 q346 q172 q179 q354 q122
             have q356 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q22) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q22 _ q154 5) _ _ _
               (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q6) q296 q355
             have q357 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q6) 128 q356
             have q358 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q255 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7500 q237 _ q254 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 7500 q33 q34 q236 q6 q9)) q357
             have q359 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q254 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 _ q236 q34 q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 _ q74 _ q3
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 _ _ _ q3 q37)))
             have q360 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q253 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 _ q14 q17 q13
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999975 25 q13))
             have q361 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
               (q34 + (OAI.NumberTheory.HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997832144409526596679198388902831025508025630720000 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 5104235503814076951950619111476523171840000 (Real.log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 25 q3))) _ q360
             have q362 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q348 q353
             have q363 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 q362
             let q365 := -q190
             let q367 : ℝ := Nat.cast (ell u)
             let q368 := q367 + q365
             let q371 := max q368 0
             let q375 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q368
             let q376 := q375 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q371 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2 + q194)
             have q377 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q190
             have q378 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q365) _ q377
             have q379 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q367) _ q378
             have q380 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q379
             have q381 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q380
             have q382 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q365
             have q383 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q190) _ q382
             have q384 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q367) _ q383
             have q385 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q384
             have q387 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q376 q367 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q367
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q367))) q385
             let q388 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q190 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q365
             let q389 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q367 + q388
             have q390 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q368
             have q391 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q371) _ q390
             have q392 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2 + q194) _ q391
             have q393 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q389 _ q392
             have q395 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q194 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2)
             have q396 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q368 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q371) _ q395
             have q397 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q389 _ q396
             let q401 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q367 + q388
             have q402 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q2 + q194) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q375 q371
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q371))
             have q403 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q401 _ q402
             have q405 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q375 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q371 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q2 + q194)) _ q379
             let q406 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q367 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q190 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q365)
             have q407 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q2) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q12)
             have q408 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q375 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q371) _ q407
             have q409 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q406 _ q408
             have q412 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2 + q194) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q375 q371
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q371))
             have q413 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q406 _ q412
             have q420 := fun (q364 : q365 = q365) (q366 : q368 = q368) (q369 : q367 = q2) (q370 : q368 ≤ q371) (q372 : q190 ≤ q12) (q373 : q371 ≤ 0) => have q386 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q381 q385
               (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q364) :); have q394 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q387 q393 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q366) :);
               have q398 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q397 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q389 _ _ q367 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q388 q367
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q367))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q369) :); have q399 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q394 q398 :);
               have q400 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q386 q399 :); have q404 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q368
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q368 q391)) q403 q370 :); have q410 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q405 q409 q372 :);
               have q411 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q404 q410 :); have q414 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q413 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q373 :); have q418 := (fun
               (q374 : q12 < q2) => have q415 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q12 q2 q409 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q406 q2
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q2 q395)) q374) q414 :); have q416 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q411 q415 :); have q417 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q400 q416 :);
               (OAI.NumberTheory.HeckeWeil.Money.crash _ q417 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q418 :)
             have q421 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q365
             have q422 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q368
             have q423 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q367
             have q424 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
             have q425 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
             have q426 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q351 q425
             have q427 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
             have q428 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q426 q427
             have q429 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q424 q428
             have q430 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q423 q429
             have q431 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q430 (ell_eq u)
             have q432 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_lt _ _ _ _ OAI.NumberTheory.HeckeWeil.Money.Translate.nzero (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q371
               (@OAI.NumberTheory.HeckeWeil.Money.Translate.nsub _ _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ q368 _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rsub q367 q190)
               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)))
             let q439 := q18 + q253
             have q440 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25 q3) _ q65
             have q441 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
               (OAI.NumberTheory.HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997832144409526596679198388902831025508025630720000 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q440
             have q442 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ q441
             have q443 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q439 _ q442
             have q444 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997832144409526596679198388902831025508025630720000 5104235503814076951950619111476523171840000
               (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
             have q445 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q4 _ q444
             have q446 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ q445
             have q447 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q439 _ q446
             let q448 := q34 + (OAI.NumberTheory.HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997832149513762100493275340853450136984548802560000 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q4)
             have q449 := OAI.NumberTheory.HeckeWeil.Money.payScale 2552117751907038475975309555738261585920000 2
               (q34 + (OAI.NumberTheory.HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997832144409526596679198388902831025508025630720000 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q4) + q439) (q448 + q439) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q447
             have q450 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2552117751907038475975309555738261585920000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
             have q451 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ q450
             have q452 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q19 + q183) _ q451
             have q453 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q452
             have q454 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q448 _ q453
             have q455 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q449 q454
             have q456 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
             have q457 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q456 2
             have q463 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
             have q464 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q463
             have q470 := fun (q458 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
               (q459 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
               have q461 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q458 :); have q462 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q459 :); have q468 := (fun (q460 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q465 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q464 q460 :); have q466 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q462 q465 :);
               have q467 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q461 q466 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q467 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q468 :)
             have q471 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q470 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
             have q472 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q457 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q471
             have q473 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q443 q455 q472
             let q474 := q18 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q19 + q23 + q28)
             have q475 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q474 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 15312706511442230855851857334429569515520000 q5 _ q34 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15312706511442230855851857334429569515520000 _ _ q4 _
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25521177519070384759753095557382615859199999999997499999999999999999999999999999999999999999999999999999997832134201055589051044485001592802554979287040000 15312706511442230855851857334429569515520000 _)))
             have q476 := OAI.NumberTheory.HeckeWeil.Money.payScale 2552117751907038475975309555738261585920000 6 (q35 + q474) (q448 + q474) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q475
             have q477 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2552117751907038475975309555738261585920000 2552117751907038475975309555738261585920000 (Real.log q22)
             have q478 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q19) _ q477
             have q479 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q28 _ q478
             have q480 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q479
             have q481 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q448 _ q480
             have q482 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q476 q481
             have q483 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2552117751907038475975309555738261585920000 _ q24 q28 q19
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2552117751907038475975309555738261585920000 _ q20 q23 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2552117751907038475975309555738261585920000 q19)))
             have q484 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q483
             let q491 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q25 + (q306 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q156)
             let q492 := q308 + q491
             have q493 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q305 + q491) q492 q22 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q305 q308 _ q22 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q272 q267 q304 q22
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q22)))
             have q495 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 q156
             have q496 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q298) _ q495
             have q497 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q25) _ q496
             have q498 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q497
             let q503 := q304 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q22
             have q504 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q156) _ q311
             have q505 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q25) _ q504
             have q506 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q503 _ q505
             have q507 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q22) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)
             have q508 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q25 + (q306 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q156)) _ q507
             have q510 := OAI.NumberTheory.HeckeWeil.Money.payZero 36
               (OAI.NumberTheory.HeckeWeil.Money.scale 2 q6 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q22 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q25 + (q306 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q156)))
             have q511 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q25
             have q512 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q306 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q156) _ q511
             have q513 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q6 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q22) _ q512
             have q515 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 q22
             have q516 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q304 _ q515
             have q517 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q491 _ q516
             have q518 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (q503 + q491) q492 q22 q517
             have q525 := fun (q485 : q298 = q267) (q486 : q156 = q25) (q487 : q156 ≤ q22) (q488 : q298 ≤ q6) (q489 : 0 < q25) => have q494 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q493
               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q491 _ q305 q298 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q298 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q306 _ _ q298 q311)))
               (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q485) :); have q499 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q305 q25
               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 _ _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q25))) q498 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q486) :);
               have q500 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q498 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q305 _ _ q22 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q272 _ q304 q22
               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q22))) q487 :); have q501 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q499 q500 :); have q502 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q494 q501 :);
               have q509 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q506 q508 q488 :); have q514 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q510 q513 q489 :); have q523 := (fun
               (q490 : q6 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q22) => have q519 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q503 _ q491 q6 q507) q518 q490 :);
               have q520 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q514 q519 :); have q521 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q509 q520 :); have q522 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q502 q521 :);
               (OAI.NumberTheory.HeckeWeil.Money.crash _ q522 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q523 :)
             have q526 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q525 q346 q172 q179 q354 q122
             have q527 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 q22) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q22 _ q154 6) _ _ _
               (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q6) q296 q526
             have q528 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q482 q484 q527
             have q529 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q473 q528
             have q533 := fun (q1 : ¬0 < ell u - u.Y) => have q433 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q432 q1 :); have q434 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q433 :);
               have q435 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q420 q421 q422 q431 (OAI.NumberTheory.HeckeWeil.Money.DB.maxA q368 0) q228 q434 :); have q436 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
               (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) _ _ _ q188 q363 q435 :); have q437 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q359 q361 q436 :);
               have q438 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q358 q437 :); have q530 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q438 q529 :); have q531 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q233 q530 :);
               have q532 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q136 q531 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q532 :)
             exact Classical.byContradiction q533)
  size := .inl ⟨by simp, (Nat.sub_add_cancel (by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 : ℝ := Nat.cast u.base.t
                                                  let q3 := Real.log q2
                                                  let q4 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 q3
                                                  let q5 := Real.log (ParamV.P u ^ 300)
                                                  let q6 := Real.log (ParamV.P u)
                                                  let q7 : ℝ := Nat.cast (Param.r u.base)
                                                  let q8 := Real.log q7
                                                  let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 (Real.log q8)
                                                  let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 (Real.log q6) + q9
                                                  let q11 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q2
                                                  let q12 := Real.log q11
                                                  let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 q12
                                                  let q14 := q10 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200
                                                    (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q13)
                                                  let q15 := q4 + (OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267 (Real.log (Real.exp
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 1733 q5) + q14
                                                  let q16 := q2 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
                                                  let q17 := Real.log q16
                                                  let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597440000000000 q17
                                                  let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400
                                                    (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200
                                                    (Real.log 1) + q18)
                                                  have q20 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                  let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 519900 q6
                                                  have q22 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ q20
                                                  have q23 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q19 _ q22
                                                  have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q23
                                                  let q25 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 1 + q21 + q19
                                                  let q26 := q25 + q15
                                                  let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 1 + q21
                                                  have q28 := OAI.NumberTheory.HeckeWeil.Money.payScale 17691280256219590715460845840377629313597439999998267 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q26
                                                    (q27 + q19 + q15) 1 q24
                                                  have q29 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17691280256219590715460845840377629313597439999998267 17691280256219590715460845840377629313597439999998267
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                  have q30 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 519900 q6) _ q29
                                                  have q31 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 1) _ q30
                                                  have q32 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q19 _ q31
                                                  have q33 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q32
                                                  have q34 := OAI.NumberTheory.HeckeWeil.Money.payScale 17691280256219590715460845840377629313597439999998267 1 q26
                                                    (OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194879999996534
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 519900 q6) + q19 + q15)
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q33
                                                  have q35 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q28 q34 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                  have q36 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17691280256219590715460845840377629313597439999998267 17691280256219590715460845840377629313597439999998267 (Real.log (Real.exp
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                  have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733 q5) _ q36
                                                  have q38 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q4 _ q37
                                                  have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q14 _ q38
                                                  have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q25 _ q39
                                                  have q41 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q33 q40 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                  have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 519900 q6
                                                  have q43 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q42
                                                  have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 1) _ q43
                                                  have q45 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q19 _ q44
                                                  let q46 := q4 + (OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194879999996534 (Real.log (Real.exp
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 1733 q5) + q14
                                                  have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q46 _ q45
                                                  let q48 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q6
                                                  let q49 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 1 + q48
                                                  let q50 := q49 + q19
                                                  have q51 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 300 (q50 + q46) (q25 + q46) q6 q47
                                                  have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 q5
                                                  have q53 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194879999996534 (Real.log (Real.exp
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q52
                                                  have q54 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q4 _ q53
                                                  have q55 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q14 _ q54
                                                  have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q50 _ q55
                                                  have q57 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 300
                                                  have q58 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q51 q56 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q57)
                                                  have q59 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q41 q58
                                                  have q60 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q35 q59
                                                  have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 176912802562195907154608458403776293135974400
                                                    (Real.log 1)
                                                  have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q61
                                                  have q63 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                    (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400
                                                    (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q62
                                                  have q64 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q49 _ q63
                                                  let q65 := OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194879999996534 (Real.log (Real.exp
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 3466 q5
                                                  let q66 := q4 + q65
                                                  let q67 := q66 + q14
                                                  have q68 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q64
                                                  have q69 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ Real.log_one
                                                  have q70 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 176912802562195907154608458403776293135974400 _) q68 q69
                                                  have q71 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17691280256219590715460845840377629313597440000000000 q17
                                                  have q72 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                    (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139097600
                                                    (Real.log 1)) _ q71
                                                  have q73 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                    (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400
                                                    (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q72
                                                  have q74 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q49 _ q73
                                                  have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q74
                                                  let q76 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q17
                                                  let q77 := OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139097600
                                                    (Real.log 1) + q76
                                                  let q78 := q49 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400
                                                    (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q77)
                                                  let q79 := q78 + q67
                                                  have q80 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 100000000 q79
                                                    (q49 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400
                                                    (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139097600
                                                    (Real.log 1) + q18)) + q67) q17 q75
                                                  have q81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q78 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 q66 _ q14 q3
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 q4 _ q65 q3
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 q3)))
                                                  have q82 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 1 q79
                                                    (q78 + (OAI.NumberTheory.HeckeWeil.Money.scale 353825605124391814309216916807552586271948800 q3 + q65 + q14)) q3 q81
                                                  have q83 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                                  have q84 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q83
                                                  have q85 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q84
                                                  have q86 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q80 q82 q85
                                                  have q87 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q70 q86
                                                  have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867148800 176912802562195907154608458403776293135974400
                                                    (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                  have q89 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q13 _ q88
                                                  have q90 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q89
                                                  have q91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q90
                                                  have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q78 _ q91
                                                  have q93 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q92 q81
                                                  have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 q12
                                                  have q95 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                    (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867148800
                                                    (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q94
                                                  have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q95
                                                  have q97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q96
                                                  have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q78 _ q97
                                                  have q108 := fun (q99 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                    (q100 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                                    have q102 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q99 :); have q103 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q100 :);
                                                    have q106 := (fun (q101 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q104 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q103
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q101) :); have q105 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q102 q104 :);
                                                    (OAI.NumberTheory.HeckeWeil.Money.crash _ q105 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q106 :)
                                                  have q109 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q108 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                  have q110 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                                  have q111 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                                  have q112 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                  have q113 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                                  have q114 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q113 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                    (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                  have q115 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q111 q114
                                                  have q116 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q115 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                                  have q117 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q110 q116
                                                  have q118 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q117
                                                  have q119 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q118 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                                  have q120 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q119 (Param.t_big u.base)
                                                  have q121 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q120
                                                  have q122 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q109 q121
                                                  have q123 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q122
                                                  have q124 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q93 q98 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q123)
                                                  let q125 := OAI.NumberTheory.HeckeWeil.Money.scale 353825605124391814309216916807552586271948800 q12
                                                  let q126 := q66 + (q10 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867148800
                                                    (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q125))
                                                  have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1061476815373175442927650750422657758815846400 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000000255211775190703847597530955573826158592000000
                                                    (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q77 _ q127
                                                  have q129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q49 _ q128
                                                  have q130 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q129
                                                  let q131 := OAI.NumberTheory.HeckeWeil.Money.scale 1061476815373175442927650750422657758815846400 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q77
                                                  let q132 := q49 + q131 + q126
                                                  have q133 := OAI.NumberTheory.HeckeWeil.Money.payScale 25521177519070384759753095557382615859199999999997500000000000000000000000000000000000000000000000000000000025521177519070384759753095557382615859200 10000 q132
                                                    (q78 + q126) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q130
                                                  have q134 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 q49 _ q131 _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 _ _ q48 _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 _)))
                                                  let q135 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000353825605124391814309216916807552586271948800 1 + q48
                                                  let q136 := q135 + q131
                                                  have q137 := OAI.NumberTheory.HeckeWeil.Money.payScale 25521177519070384759753095557382615859199999999997500000000000000000000000000000000000000000000000000000000025521177519070384759753095557382615859200 6932 q132
                                                    (q136 + q126) 1 q134
                                                  have q138 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q133 q137 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                  have q139 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q124 q138
                                                  have q140 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q87 q139
                                                  have q141 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q60 q140
                                                  have q142 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867148800
                                                    (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                  have q143 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q125 _ q142
                                                  have q144 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q143
                                                  have q145 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q144
                                                  have q146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q136 _ q145
                                                  have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139097600 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867148800
                                                    (Real.log 1)
                                                  have q148 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q76 _ q147
                                                  have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1061476815373175442927650750422657758815846400 (Real.log
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q148
                                                  have q150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q135 _ q149
                                                  have q151 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q66 + (q10 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q125))) _ q150
                                                  have q152 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q162 := fun (q153 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                    (q154 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                                    have q156 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q153 :); have q157 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _)))
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q154 :); have q160 := (fun (q155 : 1 ≤ Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) =>
                                                    have q158 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q157 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q155) :); have q159 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q156 q158 :);
                                                    (OAI.NumberTheory.HeckeWeil.Money.crash _ q159 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q160 :)
                                                  have q163 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q162 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                  have q164 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q152 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q109 q163
                                                  have q165 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q146 q151 q164
                                                  let q166 := OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999949999999999999999999999999999999999999999999999999999999957343699725205606349470598060626236792006246400
                                                    (Real.log 1) + q76
                                                  let q167 := q135 + (OAI.NumberTheory.HeckeWeil.Money.scale 1061476815373175442927650750422657758815846400 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q166)
                                                  have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q94
                                                  have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q168
                                                  have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q169
                                                  have q171 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q167 _ q170
                                                  let q172 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q13
                                                  have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 (Real.log q8)
                                                  have q174 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 (Real.log q6)) _ q173
                                                  have q175 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q172 _ q174
                                                  have q176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q175
                                                  have q177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q167 _ q176
                                                  have q178 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q11
                                                  let q180 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q2)
                                                  have q183 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q180) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q11)
                                                  have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q8) _ q183
                                                  have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q180
                                                  have q186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q11) _ q185
                                                  have q187 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q8) _ q186
                                                  have q193 := fun (q179 : q180 = q11) (q181 : q180 ≤ q8) => have q188 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q184 q187 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q179) :);
                                                    have q191 := (fun (q182 : q8 < q11) => have q189 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q180 q8 q187
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q8)) q181) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q8 q11
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q8)) q184 q182) :);
                                                    have q190 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q188 q189 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q190 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q191 :)
                                                  have q194 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q195 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                                  have q196 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q194 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q195)
                                                  have q197 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q2 q195
                                                  have q198 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                                                  have q199 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q198 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                                    (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q2 q2 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)))
                                                  have q200 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) q199
                                                  have q201 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q200 (Param.r_eq u.base)
                                                  have q202 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q197 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q201)
                                                  have q203 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q193 q196 q202
                                                  have q204 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q178 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q8) q122 q203
                                                  have q205 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q171 q177 q204
                                                  let q206 := q10 + q172
                                                  let q207 := q66 + q206
                                                  have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1061476815373175442927650750422657758815846400 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                  have q209 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q166 _ q208
                                                  have q210 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q135 _ q209
                                                  have q211 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q207 _ q210
                                                  let q212 := q135 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q166)
                                                  have q213 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 6 (q212 + q207) (q167 + q207) (Real.log
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q211
                                                  have q214 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q213 q177
                                                  have q215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 q10 _ q172 _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 _ _ q9 _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 _)))
                                                  have q216 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q212 _ q215
                                                  let q218 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q8
                                                  have q220 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q8
                                                  have q225 := fun (q217 : 0 < q218) => have q223 := (fun (q219 : q8 ≤ 0) => have q221 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q220 q219 :);
                                                    (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q221 q217 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q223 :)
                                                  let q227 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q218
                                                  let q228 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q8
                                                  let q233 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q8
                                                  let q234 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q11 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q180
                                                  let q235 := q233 + q227 + q234
                                                  have q236 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q235 (q228 + q227 + q234) q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q8
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q228 q227 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q8)))
                                                  have q237 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q235 (q233 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q218 + q234) q218 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q234 q218
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q227 _ q233 q218 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q218)))
                                                  have q239 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q11
                                                  have q240 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q180) _ q239
                                                  have q241 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q233 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q218) _ q240
                                                  have q242 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q180
                                                  have q243 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q11) _ q242
                                                  have q244 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q233 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q218) _ q243
                                                  have q254 := fun (q226 : q227 = q228) (q229 : q180 = q11) (q230 : q180 ≤ q8) (q231 : 0 < q11) => have q238 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q236 q237
                                                    (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q226) :); have q245 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q241 q244 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q229) :);
                                                    have q246 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q238 q245 :); have q247 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q244
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q233 q228 _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q8))) q230 :);
                                                    have q252 := (fun (q232 : q218 ≤ 0) => have q248 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q234 q218
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q227 _ q228 q218 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q218))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q232 :);
                                                    have q249 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q234 _ q11 q240) q231) q248 :); have q250 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q247 q249 :);
                                                    have q251 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q246 q250 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q251 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q252 :)
                                                  have q255 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q8
                                                  have q256 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q254 q255 q196 q202 q122
                                                  have q257 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q225 q256
                                                  let q259 := Real.log (q7 ^ 100)
                                                  let q265 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q6
                                                  let q266 := q265 + q233
                                                  let q267 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q259
                                                  let q268 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q11 + (q267 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q180)
                                                  let q269 := q265 + q228
                                                  let q270 := q269 + q268
                                                  have q271 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q266 + q268) q270 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q8
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q233 q228 _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q8)))
                                                  have q272 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q259
                                                  have q273 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q180) _ q272
                                                  have q274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q11) _ q273
                                                  have q275 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q266 _ q274
                                                  have q277 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 q180
                                                  have q278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q259) _ q277
                                                  have q279 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q11) _ q278
                                                  have q280 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q266 _ q279
                                                  let q285 := q265 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q8
                                                  have q286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q11) _ q273
                                                  have q287 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q285 _ q286
                                                  have q288 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q8) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)
                                                  have q289 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q11 + (q267 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q180)) _ q288
                                                  have q291 := OAI.NumberTheory.HeckeWeil.Money.payZero 36
                                                    (OAI.NumberTheory.HeckeWeil.Money.scale 2 q6 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q8 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q11 + (q267 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q180)))
                                                  have q292 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q11
                                                  have q293 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q267 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q180) _ q292
                                                  have q294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q6 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q8) _ q293
                                                  have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 q8
                                                  have q297 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q265 _ q296
                                                  have q298 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q268 _ q297
                                                  have q299 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (q285 + q268) q270 q8 q298
                                                  have q306 := fun (q258 : q259 = q228) (q260 : q180 = q11) (q261 : q180 ≤ q8) (q262 : q259 ≤ q6) (q263 : 0 < q11) => have q276 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q271 q275
                                                    (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q258) :); have q281 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q266 q11
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 _ _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q11))) q280 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q260) :);
                                                    have q282 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q280 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q266 _ _ q8
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q233 _ q265 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q8))) q261 :);
                                                    have q283 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q281 q282 :); have q284 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q276 q283 :);
                                                    have q290 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q287 q289 q262 :); have q295 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q291 q294 q263 :); have q304 := (fun
                                                    (q264 : q6 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q8) => have q300 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q285 _ q268 q6 q288) q299 q264 :); have q301 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q295 q300 :);
                                                    have q302 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q290 q301 :); have q303 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q284 q302 :);
                                                    (OAI.NumberTheory.HeckeWeil.Money.crash _ q303 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q304 :)
                                                  have q307 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q7 100
                                                  have q308 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q197 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q201)
                                                  have q309 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q308
                                                  have q310 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                                                  have q311 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q7 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q310 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99))
                                                    (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q7 99))
                                                  have q312 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
                                                  have q313 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q311 q312
                                                  have q314 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q313 (@And.left _ _ (@ParamV.P_bounds u))
                                                  have q315 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q309 q314
                                                  have q316 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q306 q307 q196 q202 q315 q122
                                                  have q317 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 q8) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q8 _
                                                    (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q8) 6) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q6) q257 q316
                                                  have q318 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q214 q216 q317
                                                  have q319 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q205 q318
                                                  have q320 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q165 q319
                                                  let q321 := OAI.NumberTheory.HeckeWeil.Money.scale 353825605124391814309216916807552586271948800 (Real.log q6) + q9 + q172
                                                  have q322 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q321 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17691280256219590715460845840377629313597439999998267 _ q65 q4 _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17691280256219590715460845840377629313597439999998267 _ _ _ _ q36))
                                                  have q323 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q212 _ q322
                                                  have q324 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17691280256219590715460845840377629313597439999998267 q17
                                                  have q325 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                    (OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999949999999999999999999999999999999999999999999999999999999957343699725205606349470598060626236792006246400
                                                    (Real.log 1)) _ q324
                                                  have q326 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q325
                                                  have q327 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q135 _ q326
                                                  let q328 := q4 + (OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267 (Real.log (Real.exp
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 3466 q5)
                                                  let q329 := q328 + q321
                                                  have q330 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q329 _ q327
                                                  have q331 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q16
                                                  let q333 : ℝ := Nat.cast u.Y
                                                  have q336 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q333
                                                  have q337 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q16 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.exp
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q336
                                                  have q338 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.exp
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _
                                                    (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q16)
                                                  have q339 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q333) _ q338
                                                  have q347 := fun (q332 : q333 ≤ q16) (q334 : Real.exp
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ q333) =>
                                                    have q340 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q337 q339 q332 :); have q342 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q337 q334 :);
                                                    have q345 := (fun (q335 : q16 < Real.exp
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) =>
                                                    have q341 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q339 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q335 :); have q343 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q341 q342 :);
                                                    have q344 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q340 q343 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q344 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q345 :)
                                                  have q348 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q333
                                                  have q349 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
                                                  have q350 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
                                                  have q351 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
                                                  have q352 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
                                                  have q353 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
                                                  have q354 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q352 q353
                                                  have q355 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
                                                  have q356 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                                                  have q357 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q355 q356
                                                  have q358 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q354 q357
                                                  have q359 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q351 q358
                                                  have q360 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q359
                                                  have q361 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
                                                  have q362 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q360 q361
                                                  have q363 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q111 q362
                                                  have q364 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
                                                  have q365 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q363 q364
                                                  have q366 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q350 q365
                                                  have q367 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q349 q366
                                                  have q368 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q367
                                                  have q369 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q348 q368
                                                  have q370 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q369 (ParamV.y_small u)
                                                  have q371 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q347 q370 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q333 _ q333 q118 q348) (@ParamV.y_big u))
                                                  have q372 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ q331 (@Real.exp_pos _) q371
                                                  have q373 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q323 q330 q372
                                                  have q374 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q328 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 q10 _ q172 _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 _ _ q9 _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 _)))
                                                  let q375 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267 q17
                                                  let q376 := OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999949999999999999999999999999999999999999999999999999999999957343699725205606349470598060626236792006246400
                                                    (Real.log 1) + q375
                                                  let q377 := OAI.NumberTheory.HeckeWeil.Money.scale 22644838727961076115789882675683365521404723200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q376
                                                  let q378 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 1 + q48 + q377
                                                  have q379 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q378 _ q374
                                                  have q380 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q329 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 _ q135 q377 _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 _ _ q48 _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 _)))
                                                  have q381 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q379 q380
                                                  have q382 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q329 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 22644838727961076115789882675683365521404723200 _ q377 q135 _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 22644838727961076115789882675683365521404723200 _ _ q376 _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 22644838727961076115789882675683365521404723200 _)))
                                                  let q383 := q135 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q376) + q329
                                                  have q384 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 128 q383 (q135 + q377 + q329) (Real.log
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q382
                                                  have q385 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q384
                                                  have q386 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q381 q385
                                                  let q387 := q328 + q206
                                                  have q388 := OAI.NumberTheory.HeckeWeil.Money.payScale 519900 340282366920938463463374607431768211456 (q378 + q387) q383 (Real.log q6 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128
                                                    (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q386
                                                  let q395 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q11 + (q267 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q180)
                                                  let q396 := q269 + q395
                                                  have q397 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q266 + q395) q396 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q266 q269 _ q8
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q233 q228 q265 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q8)))
                                                  have q399 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q180
                                                  have q400 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q259) _ q399
                                                  have q401 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q11) _ q400
                                                  have q402 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q266 _ q401
                                                  let q407 := q265 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q8
                                                  have q408 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q180) _ q272
                                                  have q409 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q11) _ q408
                                                  have q410 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q407 _ q409
                                                  have q411 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q8) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)
                                                  have q412 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q11 + (q267 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q180)) _ q411
                                                  have q414 := OAI.NumberTheory.HeckeWeil.Money.payZero 68
                                                    (OAI.NumberTheory.HeckeWeil.Money.scale 2 q6 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q8 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q11 + (q267 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q180)))
                                                  have q415 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q11
                                                  have q416 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q267 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q180) _ q415
                                                  have q417 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q6 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q8) _ q416
                                                  have q419 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q8
                                                  have q420 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q265 _ q419
                                                  have q421 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q395 _ q420
                                                  have q422 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q407 + q395) q396 q8 q421
                                                  have q429 := fun (q389 : q259 = q228) (q390 : q180 = q11) (q391 : q180 ≤ q8) (q392 : q259 ≤ q6) (q393 : 0 < q11) => have q398 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q397
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q395 _ q266 q259 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q259 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q267 _ _ q259 q272)))
                                                    (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q389) :); have q403 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q266 q11
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 _ _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q11))) q402 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q390) :);
                                                    have q404 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q402 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q266 _ _ q8
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q233 _ q265 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q8))) q391 :);
                                                    have q405 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q403 q404 :); have q406 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q398 q405 :);
                                                    have q413 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q410 q412 q392 :); have q418 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q414 q417 q393 :); have q427 := (fun
                                                    (q394 : q6 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q8) => have q423 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q407 _ q395 q6 q411) q422 q394 :); have q424 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q418 q423 :);
                                                    have q425 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q413 q424 :); have q426 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q406 q425 :);
                                                    (OAI.NumberTheory.HeckeWeil.Money.crash _ q426 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q427 :)
                                                  have q430 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q429 q307 q196 q202 q315 q122
                                                  have q431 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q8) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q8 _
                                                    (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q8) 5) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q6) q257 q430
                                                  have q432 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q6) 128 q431
                                                  have q433 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q388 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 519900 q378 _ q387 q6
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 519900 _ q27 q377 q6 (@OAI.NumberTheory.HeckeWeil.Money.payRight 519900 q48 q21 _ q6 q43))) q432
                                                  have q434 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q373 q433
                                                  have q435 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200
                                                    (Real.log 1)
                                                  have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q375 _ q435
                                                  have q437 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 22644838727961076115789882675683365521404723200 (Real.log
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q436
                                                  have q438 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q27 _ q437
                                                  have q439 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q387 _ q438
                                                  have q440 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 22644838727961076115789882675683365521404723200 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200
                                                    (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                  let q441 := OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200
                                                    (Real.log 1) + q375
                                                  have q442 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q441 _ q440
                                                  have q443 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q27 _ q442
                                                  have q444 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q387 _ q443
                                                  let q445 := q27 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400
                                                    (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q441)
                                                  have q446 := OAI.NumberTheory.HeckeWeil.Money.payScale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 1
                                                    (q27 + (OAI.NumberTheory.HeckeWeil.Money.scale 22644838727961076115789882675683365521404723200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q441) + q387) (q445 + q387)
                                                    (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q444
                                                  have q447 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q328 _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payRight 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 q172 _ q10 _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 _ _ q13 _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 _)))
                                                  have q448 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q445 _ q447
                                                  have q449 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q446 q448
                                                  have q450 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q152 1
                                                  have q456 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
                                                  have q457 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q456
                                                  have q463 := fun (q451 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                                    (q452 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                                    have q454 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) q451 :); have q455 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _)))
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) q452 :);
                                                    have q461 := (fun (q453 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
                                                    have q458 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) q457 q453 :); have q459 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q455 q458 :);
                                                    have q460 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q454 q459 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q460 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q461 :)
                                                  have q464 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q463 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                  have q465 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log
                                                    (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q450 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q464
                                                  have q466 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q439 q449 q465
                                                  have q467 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q445 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q328 q14 q5 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ _ q4 q5
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ _ _ q5 q52)))
                                                  have q468 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17691280256219590715460845840377629313597439999998267 1733 q17
                                                  have q469 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                    (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200
                                                    (Real.log 1)) _ q468
                                                  have q470 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                                    (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400
                                                    (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q469
                                                  have q471 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q27 _ q470
                                                  have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q471
                                                  have q473 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (ParamV.P u ^ 300 :)
                                                  have q474 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q309 q314
                                                  have q475 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 q474
                                                  have q480 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (ParamV.P u ^ 300 :)
                                                  have q481 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q16) _ q480
                                                  have q482 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q333 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast (ell u))) _ q481
                                                  have q483 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Nat.cast (ell u))
                                                  have q484 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q333) _ q483
                                                  have q485 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q16 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (ParamV.P u ^ 300) :) _ q484
                                                  have q492 := fun (q476 : (Nat.cast (ell u) = ParamV.P u ^ 300 :)) (q477 : q333 ≤ q16) (q478 : Nat.cast (ell u) < q333) =>
                                                    have q486 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q482 q485 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q476) :);
                                                    have q487 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q486 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q333 q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q333
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q333 q336)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q16
                                                    (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q16))) q477) :); have q490 := (fun (q479 : (q16 < ParamV.P u ^ 300 :)) => have q488 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q16 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q16
                                                    (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q16))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ q481) q479) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q333
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ q483)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q333
                                                    (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q333 q336)) q478) :); have q489 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q487 q488 :);
                                                    (OAI.NumberTheory.HeckeWeil.Money.crash _ q489 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q490 :)
                                                  have q493 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ell u))
                                                  have q494 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
                                                  have q495 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
                                                  have q496 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q312 q495
                                                  have q497 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
                                                  have q498 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q496 q497
                                                  have q499 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q494 q498
                                                  have q500 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q493 q499
                                                  have q501 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q500 (ell_eq u)
                                                  have q502 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q348 q493
                                                  have q512 := fun (q1 : ¬u.Y ≤ ell u) => have q503 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q502 q1 :); have q504 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q503 :);
                                                    have q505 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q492 q501 q370 q504 :); have q506 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q473 _ _ _ q331 q475 q505 :);
                                                    have q507 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q467 q472 q506 :); have q508 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q466 q507 :);
                                                    have q509 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q434 q508 :); have q510 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q320 q509 :);
                                                    have q511 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q141 q510 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q511 :)
                                                  exact Classical.byContradiction q512))).le⟩
  rat e _ := (d.mono (h.le.trans le_sup_left)).rat_nsmul _ (h.rat_anchor e)
  sep _ i j hij := (hij (Subsingleton.elim _ _)).elim
  cov g hg e e' he _ := by rw [(d (hg.mono h.le)).act_nsmul, h.cov_anchor hg he]

open Classical in
def pair {X : AV} (τ : X) : Finset X := {0, τ}

@[simp] lemma mem_pair {τ i : X} : i ∈ pair τ ↔ i = 0 ∨ i = τ := by simp [pair]

lemma pair_tors {τ : X} (ht : u.D • τ = 0) (i : pair τ) : u.D • i.val = 0 := by
  rcases mem_pair.mp i.property with h|h
  · rw [h, smul_zero]
  · rw [h, ht]

lemma pair_nonempty (τ : X) : Nonempty (pair τ) := ⟨0, by simp⟩

lemma Origin.marks_pair (h : Origin S u p T K a) {τ : X} (ht : u.D • τ = 0)
    (hsep : ∀ e : Pad p, ∀ x y : X, u.D • x = u.D • y → x ≠ y → X.chord (.fin e) x y = 1) :
    Marks u K (ordSw u) (fun e : Pad p => fun i : pair τ => anchor T a e + i.val) where
  pos := ordSw_pos u
  size := .inr ⟨by classical simpa [pair] using Finset.card_insert_le 0 ({τ} : Finset X),
    by (set_option backward.isDefEq.respectTransparency false in
        have q2 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
        have q3 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
        have q4 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
        have q5 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q4
        have q12 := fun (q6 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ Real.log 1)
          (q7 : @LT.lt ℝ _ 0 1) => have q10 := (fun (q8 : 1 < OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) => OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _
          (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) 2) q7 q8) q6 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q10 :)
        let q14 : ℝ := Nat.cast (Param.r u.base)
        let q15 := q14 ^ 100
        let q16 : ℝ := Nat.cast (ordSw u)
        let q17 := q15 * q16
        let q18 := Real.log q17
        let q19 := q16 + 1
        let q20 := q19 * Nat.cast u.Y
        let q21 := Real.log q20
        let q23 : ℝ := Nat.cast u.base.t
        let q24 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q23
        let q25 := Real.log q24
        let q26 := q25 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q28 := Real.log q19
        let q29 := Real.log q16
        let q31 := Real.log q23
        let q33 := Real.log q15
        let q35 := Real.log (Nat.cast u.Y)
        let q37 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q23)
        let q38 := Real.log q14
        let q41 := Real.log (q23 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
        let q51 := OAI.NumberTheory.HeckeWeil.Money.scale 1000000 q24
        let q52 := q51 + OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456000000 (Real.log 1)
        let q53 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q21
        let q54 := OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145600000000000000 q35
        let q55 := q53 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q28 + q54)
        let q56 := q52 + q55
        let q57 := OAI.NumberTheory.HeckeWeil.Money.scale 1000000 q38
        let q58 := q57 + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999998999999999999999999999999999999999999999999999999999999999696798202602436200900229323540071570546360250690000 (Real.log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q59 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2358497085129024490264649404109585473601535999999306899999999999999999999999999999999999999999999999999999789820514044008774464038967077977612702736925778308 340282366920938463463374607431768211455999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
        have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q59
        have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q58 _ q60
        have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q56 _ q61
        let q63 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456000000 q31
        let q64 := OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145600000000000000 q41 + q63
        let q65 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q33
        let q66 := OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000 (Real.log (Real.exp
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q65
        let q67 := q64 + q66
        let q68 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q18
        let q69 := q68 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q29
        let q70 := OAI.NumberTheory.HeckeWeil.Money.scale 1000000 q37
        let q71 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456000000 q25
        let q72 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456000000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q71
        let q73 := q70 + q72
        let q74 := q69 + q73
        let q75 := q67 + q74
        have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q75 _ q62
        let q77 := OAI.NumberTheory.HeckeWeil.Money.scale 2358497085129024490264649404109585473601535999999306899999999999999999999999999999999999999999999999999999789820514044008774464038967077977612702736925778308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q58 + q56
        let q78 := q77 + q75
        let q79 := OAI.NumberTheory.HeckeWeil.Money.scale 2358837367495945428728112778717017241812991999999306799999999999999999999999999999999999999999999999999999789820514044008774464038967077977612702736925778308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q58 + q56
        have q80 := OAI.NumberTheory.HeckeWeil.Money.payScale 34028236692093846346337460743176821145599999999990000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q78 (q79 + q75) 1 q76
        have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 34028236692093846346337460743176821145599999999990000 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
        have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
          (OAI.NumberTheory.HeckeWeil.Money.scale 2358497085129024490264649404109585473601535999999306899999999999999999999999999999999999999999999999999999789820514044008774464038967077977612702736925778308 1) _ q81
        have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q58 _ q82
        have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q56 _ q83
        have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q75 _ q84
        have q86 := OAI.NumberTheory.HeckeWeil.Money.payScale 34028236692093846346337460743176821145599999999990000 1 q78
          (OAI.NumberTheory.HeckeWeil.Money.scale 2358497085129024490264649404109585473601535999999306899999999999999999999999999999999999999999999999999999789820514044008774464038967077977612702736925778308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 68056473384187692692674921486353642291199999999980000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q58 + q56 + q75)
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q85
        have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 34028236692093846346337460743176821145599999999990000 q66 _ q64 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 34028236692093846346337460743176821145599999999990000 _ _ q65 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 34028236692093846346337460743176821145599999999990000 34028236692093846346337460743176821145599999999990000 _)))
        have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q77 _ q88
        have q92 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1000000 q38
        have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
          (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999998999999999999999999999999999999999999999999999999999999999696798202602436200900229323540071570546360250690000 (Real.log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q92
        have q94 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
          (OAI.NumberTheory.HeckeWeil.Money.scale 2358497085129024490264649404109585473601535999999306899999999999999999999999999999999999999999999999999999789820514044008774464038967077977612702736925778308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q93
        have q95 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q56 _ q94
        let q96 := OAI.NumberTheory.HeckeWeil.Money.scale 68056473384187692692674921486353642291199999999980000 (Real.log (Real.exp
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q65
        let q97 := q64 + q96 + q74
        have q98 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q97 _ q95
        let q99 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q38
        let q100 := q99 + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999998999999999999999999999999999999999999999999999999999999999696798202602436200900229323540071570546360250690000 (Real.log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q101 := OAI.NumberTheory.HeckeWeil.Money.scale 2358497085129024490264649404109585473601535999999306899999999999999999999999999999999999999999999999999999789820514044008774464038967077977612702736925778308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q100
        let q102 := q101 + q56
        have q103 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 100 (q102 + q97) (q77 + q97) q38 q98
        have q104 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q96 _ q64 q33 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q65 _ _ q33
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q33)))
        have q105 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q102 _ q104
        have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q101 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 340282366920938463463374607431768211456000000 q52 _ q55 _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431768211456000000 _ _ q51 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211456000000 340282366920938463463374607431768211456000000 _)))
        let q108 := OAI.NumberTheory.HeckeWeil.Money.scale 68056473384187692692674921486353642291199999999980000 (Real.log (Real.exp
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 20000 q33
        let q109 := q64 + q108 + q74
        have q110 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _ q107
        have q114 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 34028236692093846346337460743176821145600000000000000 _ q64 q108 q41
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 34028236692093846346337460743176821145600000000000000 _ _ q63 q41 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 34028236692093846346337460743176821145600000000000000 q41)))
        let q115 := q51 + OAI.NumberTheory.HeckeWeil.Money.scale 680564733841876926926749214863536422912000000 (Real.log 1)
        let q116 := q101 + (q115 + q55)
        have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ q114
        let q118 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q41
        let q119 := q118 + q63
        let q120 := q116 + (q119 + q108 + q74)
        have q121 := OAI.NumberTheory.HeckeWeil.Money.payScale 340282366920938463463374607431768211456000000 100000000 q120 (q116 + q109) q41 q117
        have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 340282366920938463463374607431768211456000000 q119 _ q108 q31
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431768211456000000 q63 _ q118 q31
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211456000000 340282366920938463463374607431768211456000000 q31)))
        have q123 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ q122
        let q124 := q118 + OAI.NumberTheory.HeckeWeil.Money.scale 680564733841876926926749214863536422912000000 q31
        let q125 := q124 + q108
        let q126 := q125 + q74
        have q127 := OAI.NumberTheory.HeckeWeil.Money.payScale 340282366920938463463374607431768211456000000 1 q120 (q116 + q126) q31 q123
        have q129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q101 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000000 _ q115 q55 q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000000 _ q51 _ q24
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1000000 q24)))
        have q130 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q129
        have q131 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1000000 q73 _ q69 q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000000 q70 _ q72 q37
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1000000 1000000 q37)))
        let q132 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q24 + OAI.NumberTheory.HeckeWeil.Money.scale 680564733841876926926749214863536422912000000 (Real.log 1)
        have q133 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q101 + (q132 + q55)) _ q131
        have q136 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q101 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q55 q132 q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q53 _ q21
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q21)))
        let q137 := OAI.NumberTheory.HeckeWeil.Money.scale 2000000 q37
        let q138 := q137 + q72
        let q139 := q125 + (q69 + q138)
        have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ q136
        let q141 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q21
        have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q141 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q54 q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q28))
        have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q132 _ q142
        have q144 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q101 _ q143
        have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ q144
        have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 34028236692093846346337460743176821145600000000000000 10000 q35
        let q147 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q28
        have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q147 _ q146
        have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q141 _ q148
        have q150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q132 _ q149
        have q151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q101 _ q150
        have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ q151
        have q153 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q145 q152
        have q155 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q33
        have q156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68056473384187692692674921486353642291199999999980000 (Real.log (Real.exp
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q155
        have q157 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q124 _ q156
        let q158 := q68 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q29
        have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q158 + q138) _ q157
        let q160 := q132 + (q141 + (q147 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145600000000010000 q35))
        let q161 := q101 + q160
        have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q161 _ q159
        have q163 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q29
        have q164 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ q163
        have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q138 _ q164
        have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q165
        have q167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q161 _ q166
        have q168 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q162 q167
        have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q124 + q96) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q158 _ q138 q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q68 _ _ q18
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q18)))
        have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q161 _ q169
        let q172 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q18 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q29
        have q173 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q172 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431768211456000000 _ q72 q137 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 340282366920938463463374607431768211456000000 _ _ q71 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 340282366920938463463374607431768211456000000 _)))
        let q174 := q119 + q96
        have q175 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _ q173
        have q176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q161 _ q175
        have q177 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q96 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431768211456000000 q63 _ q118 q31
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211456000000 340282366920938463463374607431768211456000000 q31))
        have q178 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q172 + q138) _ q177
        have q179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q161 _ q178
        have q180 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q176 q179
        have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211456000000 340282366920938463463374607431768211456000000 q25
        have q182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q181
        have q183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q137 _ q182
        have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q172 _ q183
        have q185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _ q184
        have q186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q161 _ q185
        have q192 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211456000000 2358497085129024490264649404109585473601535999999306899999999999999999999999999999999999999999999999999999789820173761641853525575503703370180934525469778308 1
        have q193 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q192
        have q194 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q100 _ q193
        have q195 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q160 _ q194
        let q196 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 680564733841876926926749214863536422912000000 q25
        let q197 := q172 + (q137 + q196)
        let q198 := q174 + q197
        have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q195
        let q200 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q100 + q160 + q198
        have q201 := OAI.NumberTheory.HeckeWeil.Money.payScale 340282366920938463463374607431768211455999999999899999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887097068 6931 q200
          (q161 + q198) 1 q199
        have q202 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114559999999998999999999999999999999999999999999999999999999999999999999696798202602436200900229323540071570546360250690000 3402823669209384634633746074317682114559999999998999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678870970680000
          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ q202
        have q204 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
          (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q203
        have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q160 _ q204
        have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q205
        let q207 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q99 + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999997999999999999999999999999999999999999999999999999999999999393552168497172679800208408381177011225231221370000
          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q160 + q198
        have q208 := OAI.NumberTheory.HeckeWeil.Money.payScale 340282366920938463463374607431768211455999999999899999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887097068 10000 q200 q207
          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q206
        have q210 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114559999999998999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678870970680000 3402823669209384634633746074317682114559999999998999999999999999999999999999999999999999999999999999999999696798202602436200900229323540071570546360250690000
          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q211 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ q210
        have q212 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
          (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q211
        have q213 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q160 _ q212
        have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q213
        let q215 := q99 + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999998999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678870970680000 (Real.log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q216 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q215 + q160 + q198
        have q217 := OAI.NumberTheory.HeckeWeil.Money.payScale 340282366920938463463374607431768211455999999999899999999999999999999999999999999999999999999999999999999969679820260243620090022932354007157054636025069 10000 q216 q207
          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q214
        have q218 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211456000000 2358837367495945428728112778717017241812991999999306799999999999999999999999999999999999999999999999999999789820514044008774464038967077977612702736925778308 1
        have q219 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q218
        have q220 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q215 _ q219
        have q221 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q160 _ q220
        have q222 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q221
        let q223 := OAI.NumberTheory.HeckeWeil.Money.scale 2358837367495945428728112778717017241812991999999306799999999999999999999999999999999999999999999999999999789820854326375695402502430452585044470948381778308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q215
        let q224 := q223 + q160
        have q225 := OAI.NumberTheory.HeckeWeil.Money.payScale 340282366920938463463374607431768211455999999999899999999999999999999999999999999999999999999999999999999969679820260243620090022932354007157054636025069 6932 q216
          (q224 + q198) 1 q222
        have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q197 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 34028236692093846346337460743176821145599999999990000 q66 q96 q119 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 34028236692093846346337460743176821145599999999990000 _ _ q65 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 34028236692093846346337460743176821145599999999990000 34028236692093846346337460743176821145599999999990000 _)))
        have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q224 _ q228
        have q230 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q132 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 34028236692093846346337460743176821145599999999990000 _ _ q141 q35
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 34028236692093846346337460743176821145599999999990000 _ _ q147 q35
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 34028236692093846346337460743176821145600000000010000 34028236692093846346337460743176821145599999999990000 q35)))
        have q231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q223 _ q230
        let q232 := q119 + q66 + q197
        have q233 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q232 _ q231
        have q235 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q132 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 34028236692093846346337460743176821145600000000000000 _ _ q141 q35
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 34028236692093846346337460743176821145600000000000000 q54 _ q147 q35
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 34028236692093846346337460743176821145600000000000000 34028236692093846346337460743176821145600000000000000 q35)))
        have q236 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q223 _ q235
        have q237 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q232 _ q236
        have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q66 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 34028236692093846346337460743176821145600000000000000 q118 _ q63 q41
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 34028236692093846346337460743176821145600000000000000 q41))
        have q239 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q197 _ q238
        let q240 := q147 + q54
        let q241 := q141 + q240
        let q242 := q132 + q241
        let q243 := q223 + q242
        have q244 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _ q239
        have q248 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q67 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1000000 _ _ q172 q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000000 q70 q137 q196 q37
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1000000 1000000 q37)))
        have q249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _ q248
        let q250 := q67 + (q172 + (q70 + q196))
        have q251 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q250 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000000 q223 _ q242 q38 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1000000 q215 _ _ q38
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000000 q99 q57 _ q38 q92)))
        let q253 := q57 + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999998999999999999999999999999999999999999999999999999999999999696797522037702359023302396790856707009937338680000 (Real.log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        let q254 := OAI.NumberTheory.HeckeWeil.Money.scale 2358837367495945428728112778717017241812991999999306799999999999999999999999999999999999999999999999999999789820514044008774464038967077977612702736925778308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q253
        let q255 := q254 + q242
        have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q255 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431768211456000000 _ _ q67 q25
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431768211456000000 _ _ q172 q25 (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431768211456000000 _ q196 q70 q25 q182)))
        have q257 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2358837367495945428728112778717017241812991999999306799999999999999999999999999999999999999999999999999999789820514044008774464038967077977612702736925778308 340282366920938463463374607431768211456000000 1
        have q258 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q257
        have q259 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q253 _ q258
        have q260 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q259
        have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q250 _ q260
        have q262 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q256 q261
        have q263 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114559999999998999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678870970680000 43556142965880123323311949751266331066368000000
          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q264 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q57 _ q263
        have q265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
          (OAI.NumberTheory.HeckeWeil.Money.scale 2358837367495945428728112778717017241812991999999306799999999999999999999999999999999999999999999999999999789820854326375695402502430452585044470948381778308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q264
        have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q265
        have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q250 _ q266
        let q268 := OAI.NumberTheory.HeckeWeil.Money.scale 2358837367495945428728112778717017241812991999999306799999999999999999999999999999999999999999999999999999789820854326375695402502430452585044470948381778308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q57 + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999998999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678870970680000
          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q242 + q250
        have q269 := OAI.NumberTheory.HeckeWeil.Money.payScale 340282366920938463463374607431768211456000000 128 q268
          (OAI.NumberTheory.HeckeWeil.Money.scale 2358837367495945428728112778717017241812991999999306799999999999999999999999999999999999999999999999999999789820854326375695402502430452585044470948381778308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q253 + q242 + q250) (Real.log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q267
        have q270 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q269
        have q271 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q262 q270
        let q272 := q70 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q71)
        let q273 := q67 + (q172 + q272)
        have q274 := OAI.NumberTheory.HeckeWeil.Money.payScale 1000000 340282366920938463463374607431768211456 (q255 + q273) q268 q26 q271
        have q275 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1000000 q24
        have q276 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 680564733841876926926749214863536422912000000 (Real.log 1)) _ q275
        have q277 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q241 _ q276
        have q278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q254 _ q277
        have q279 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q273 _ q278
        have q282 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q18
        have q283 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q29) _ q282
        have q284 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q272 _ q283
        have q285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q67 _ q284
        have q286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q254 + (q115 + q241)) _ q285
        have q287 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q254 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q241 _ q115 q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q141 q53 q240 q21
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q21)))
        let q288 := q67 + (q158 + q272)
        have q289 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q288 _ q287
        have q291 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211456000000 340282366920938463463374607431768211456000000 (Real.log 1)
        have q292 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q51 _ q291
        have q293 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q53 + q240) _ q292
        have q294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q254 _ q293
        have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q288 _ q294
        let q296 := q52 + (q53 + q240)
        have q297 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114559999999998999999999999999999999999999999999999999999999999999999999696797522037702359023302396790856707009937338680000 680564733841876926926749214863536422912000000
          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q57 _ q297
        have q299 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
          (OAI.NumberTheory.HeckeWeil.Money.scale 2358837367495945428728112778717017241812991999999306799999999999999999999999999999999999999999999999999999789820514044008774464038967077977612702736925778308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q298
        have q300 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q296 _ q299
        have q301 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q288 _ q300
        let q302 := OAI.NumberTheory.HeckeWeil.Money.scale 2358837367495945428728112778717017241812991999999306799999999999999999999999999999999999999999999999999999789820514044008774464038967077977612702736925778308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q57 + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999998999999999999999999999999999999999999999999999999999999999696798202602436200900229323540071570546360250680000
          (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
        let q303 := q302 + q296
        have q304 := OAI.NumberTheory.HeckeWeil.Money.payScale 340282366920938463463374607431768211456000000 2 (q254 + q296 + q288) (q303 + q288) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q301
        have q305 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q158 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431768211456000000 _ q72 q70 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 340282366920938463463374607431768211456000000 _ _ q71 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 340282366920938463463374607431768211456000000 _)))
        have q306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q67 _ q305
        have q307 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q303 _ q306
        have q308 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q304 q307
        have q310 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q52 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q240 q53 q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q147 q54 q28
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q28)))
        have q311 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q302 _ q310
        let q312 := q67 + (q158 + q73)
        have q313 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q312 _ q311
        have q314 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114559999999998999999999999999999999999999999999999999999999999999999999696798202602436200900229323540071570546360250680000 10000 (Real.log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q315 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q57 _ q314
        have q316 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
          (OAI.NumberTheory.HeckeWeil.Money.scale 2358837367495945428728112778717017241812991999999306799999999999999999999999999999999999999999999999999999789820514044008774464038967077977612702736925778308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999990000
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q315
        have q317 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q56 _ q316
        have q318 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q312 _ q317
        have q319 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 1 (q302 + q56 + q312) (q79 + q312) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q318
        have q320 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q74 q67 q29 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q158 q69 q73 q29 q164))
        have q321 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q319 q320
        have q330 := fun (q13 : q18 ≤ q21) (q22 : OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q26 ≤ q24) (q27 : q28 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q29) (q30 : q25 = Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q31) (q32 : q18 = q33 + q29) (q34 : q21 = q28 + q35) (q36 : q37 ≤ q38)
          (q39 : q37 = q24) (q40 : q35 ≤ q41) (q42 : OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q41 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q31) (q43 : Real.log (Real.exp
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q35) (q44 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q45 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q46 : Real.log 1 = 0) (q47 : q33 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q38) (q48 : Real.log (Real.exp
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
          (q49 : OAI.NumberTheory.HeckeWeil.Money.scale 1
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) =>
          have q87 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q80 q86 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q49) :); have q90 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q85 q89
          (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q48) :); have q91 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q87 q90 :); have q106 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q103 q105
          (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q47) :); have q111 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 340282366920938463463374607431768211456000000 _) q110
          (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q46) :); have q112 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q106 q111 :); have q113 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q91 q112 :);
          have q128 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q121 q127 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q42) :); have q134 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q130 q133
          (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q39) :); have q135 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q128 q134 :); have q154 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q140 q153
          (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q21 _ q34) :); have q171 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q168 q170 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q18 _ q32) :);
          have q187 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q180 q186 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q25 _ q30) :); have q188 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q171 q187 :);
          have q189 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q154 q188 :); have q190 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q135 q189 :); have q191 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q113 q190 :);
          have q209 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q201 q208 q45 :); have q226 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q217 q225 q44 :);
          have q227 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q209 q226 :); have q234 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q229 q233 q43 :);
          have q245 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q237 q244 q40 :); have q246 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q234 q245 :); have q247 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q227 q246 :);
          have q252 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q249 q251 q36 :); have q280 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q274 q279 q22 :);
          have q281 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q252 q280 :); have q290 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q286 q289 q13 :);
          have q322 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q313 q321 q27 :); have q328 := (fun (q50 : Real.log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log
          (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) => have q309 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q295 q308 q50 :);
          have q323 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q309 q322 :); have q324 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q290 q323 :); have q325 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q281 q324 :);
          have q326 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q247 q325 :); have q327 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q191 q326 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q327 :) :);
          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q328 :)
        have q331 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q17
        have q332 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q20
        have q333 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
        have q334 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q23 q333
        have q335 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q14
        have q336 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
        have q337 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q336 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q23 q23 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q23)))
        have q338 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q335 q337
        have q339 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q338 (Param.r_eq u.base)
        have q340 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q334 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q339)
        have q341 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q340
        have q342 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
        have q343 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q14 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q342 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q15
          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q14 q14 _ _ q335 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q14 99))
        have q344 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
        have q345 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q343 q344
        have q346 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q345 (@And.left _ _ (@ParamV.P_bounds u))
        have q347 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q341 q346
        have q348 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 q347
        have q349 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ell u))
        have q350 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
        have q351 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
        have q352 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q344 q351
        have q353 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
        have q354 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q352 q353
        have q355 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q350 q354
        have q356 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q349 q355
        have q357 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q356 (ell_eq u)
        have q358 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q348 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q357)
        have q359 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q349 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q17 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q16 q16 _ q15
          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q16) q343) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q16 q15))
        have q360 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q359 (ell_ordSw u)
        have q361 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q360
        have q362 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q358 q361
        have q366 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast (ell u))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q17)
        have q367 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q20) _ q366
        have q368 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Nat.cast (ell u))
        have q369 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q17) _ q368
        have q370 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q20) _ q369
        have q376 := fun (q363 : Nat.cast (ell u) = q17) (q364 : Nat.cast (ell u) < q20) => have q371 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q367 q370 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q363) :); have q374 := (fun
          (q365 : q20 < q17) => have q372 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q20 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q20
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q20)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q17 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q17 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q17))) q365)
          (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ q368)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q20
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q20)) q364) :); have q373 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q371 q372 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q373 :) :);
          (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q374 :)
        have q377 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul u.Y (ordSw u + 1)
        have q378 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast u.Y)
        have q379 := OAI.NumberTheory.HeckeWeil.Money.Translate.nadd (ordSw u) 1
        have q380 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q16
        have q381 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
        have q382 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ 1 q380 q381
        have q383 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q379 q382
        have q384 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q378 q383
        have q385 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.Y) q19
        have q386 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q384 q385
        have q387 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q377 q386
        have q388 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q387 q349
        have q393 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q24
        have q403 := fun (q394 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
          (q395 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
          have q397 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q394 :); have q398 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q395 :); have q401 := (fun (q396 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
          have q399 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q398 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q396) :); have q400 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q397 q399 :);
          (OAI.NumberTheory.HeckeWeil.Money.crash _ q400 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q401 :)
        have q404 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q403 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
        have q405 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
        have q406 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
        have q407 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
        have q408 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q407 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
        have q409 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q381 q408
        have q410 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q409 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
        have q411 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q405 q410
        have q412 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q411
        have q413 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q23
        have q414 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q412 q413
        have q415 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q414 (Param.t_big u.base)
        have q416 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q415
        have q417 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q404 q416
        have q418 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q393 128 q417
        have q419 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q19
        have q420 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q16
        have q421 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q420 1
        have q422 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q380
        have q423 := OAI.NumberTheory.HeckeWeil.Money.DB.addNP _ _ q422 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
        let q427 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q16
        have q428 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q19) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q16)
        have q429 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ q428
        have q430 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3 q16 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q19) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1)
        have q431 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q429 q430
        have q435 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + (q427 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q19))
          (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q16 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q19)) q16 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q16
          (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q427 _ _ q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q16)))
        have q441 := fun (q424 : q19 = q19) (q425 : 1 ≤ q16) => have q432 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q424 :); have q433 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q19 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q427 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q19))) q431 q432 :);
          have q434 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q430 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q16
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 q16))) q425 :); have q439 := (fun (q426 : q427 < q19) => have q436 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q435 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q19
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q427 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q19))) q426 :); have q437 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q434 q436 :);
          have q438 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q433 q437 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q438 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q439 :)
        have q442 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q19
        have q443 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ q380
        have q451 := fun (q444 : 0 < q17) (q445 : 0 ≤ q15) => have q449 := (fun (q446 : q16 ≤ 0) => have q447 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q445 q446 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q447 q444 :) :);
          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q449 :)
        have q452 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q14 50
        have q453 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q451 q362 q452
        have q454 := OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q443 q453
        have q455 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q441 q442 q454
        have q456 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q419 _ q427 _ q421 q423 q455
        have q457 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q417
        have q458 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q362
        have q459 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q349
        have q462 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q334 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q339)
        have q463 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q23 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q464 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q463 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q333)
        have q465 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
        have q466 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
        have q467 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
        have q468 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
        have q469 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
        have q470 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q468 q469
        have q471 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
        have q472 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
        have q473 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q471 q472
        have q474 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q470 q473
        have q475 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q467 q474
        have q476 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q475
        have q477 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
        have q478 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q476 q477
        have q479 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q381 q478
        have q480 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
        have q481 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q479 q480
        have q482 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q466 q481
        have q483 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q465 q482
        have q484 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q413 q483
        have q485 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q378 q484
        have q486 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q485 (ParamV.y_small u)
        have q487 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _
          (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q412 q378) (@ParamV.y_big u))) q486
        have q488 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q413
        have q489 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q488
        have q490 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q14 100
        have q491 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
        have q497 := fun (q1 : ¬u.Y * (ordSw u + 1) ≤ ell u) => have q389 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q388 q1 :); have q390 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q389 :);
          have q391 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q376 q360 q390 :); have q392 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q331 _ _ _ q332 q362 q391 :);
          have q460 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q459 q390 :); have q461 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q460 :);
          have q492 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q330 q392 q418 q456 q457 q458 q461 q462 q464 q487 q489 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _)
          (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q412 q378)
          (@ParamV.y_big u))) OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower Real.log_one q490 (@Real.log_exp _) q491 :); have q493 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q12
          (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q492) OAI.NumberTheory.HeckeWeil.Money.DB.onePos :); have q494 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q5 q493 :); have q495 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q3 q494 :);
          have q496 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q2 q495 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q496 :)
        exact Classical.byContradiction q497)⟩
  rat e i := (d.mono (h.le.trans le_sup_left)).rat_add (h.rat_anchor e)
    ((h.grid _ (pair_tors ht i)).mono le_sup_left)
  sep e i j hij := by
    apply hsep
    · rw [smul_add, smul_add, pair_tors ht i, pair_tors ht j]
    · exact fun he => hij (Subtype.ext (add_left_cancel he))
  cov g hg e e' he i := by
    rw [(d (hg.mono h.le)).act_add, h.cov_anchor hg he, (h.grid _ (pair_tors ht i)).act hg]

end SAV.Approx
