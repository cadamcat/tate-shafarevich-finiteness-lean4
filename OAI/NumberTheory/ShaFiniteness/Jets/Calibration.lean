-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Fixture
public import OAI.NumberTheory.ShaFiniteness.Jets.Localization
public import OAI.NumberTheory.ShaFiniteness.Green.Clear

/-!
## Uniform clearing and archimedean calibration of tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter Jet Classical

/-- A common formal disk scale. -/
structure Caliber (E : Geo) (u : Param) where
  a : ℕ
  a_pos : 0 < a
  fin (p : Nat.Primes) (e : ℂ ≃+* Cp p) : (World.fin e).v a * E.slack (.fin e) ≤ 1
  slack (e : AutC) : E.slack (.inf e) ^ 1000 ≤ u.L
  m : ℕ
  m_def : m = (a*u.D) ^ 650
  m_bound : (m:ℝ) ≤ mMax u

namespace Caliber

set_option maxHeartbeats 4000000 in
lemma available (E : Geo) : ∀ᶠ u in large, Nonempty (Caliber E u) := by
  obtain ⟨a,ha,hf⟩ := clear_slack E
  filter_upwards [Param.tendsto_L.eventually
    (eventually_ge_atTop (max 2 (E.Cgeo:ℝ) ^ 1000)),
    Param.tendsto_L.eventually (eventually_ge_atTop (a:ℝ))] with u hu hu'
  exact ⟨a,ha,hf,fun e => by simpa using hu,_,rfl,by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 : ℝ := Nat.cast (Param.D u)
                                                      let q3 := q2 * Nat.cast a
                                                      let q4 := q3 ^ 650
                                                      let q5 := Real.log q4
                                                      let q6 := HeckeWeil.Money.scale 2306969600 (Real.log (Nat.cast a))
                                                      have q7 := HeckeWeil.Money.payRight _ _ _ q6 _ (HeckeWeil.Money.payLeaf 0 3549184 q5)
                                                      let q8 := Real.log q2
                                                      let q9 := HeckeWeil.Money.scale 2306969600 q8
                                                      let q10 := Real.log q3
                                                      let q11 := HeckeWeil.Money.scale 2306969600 q10
                                                      let q12 := HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984715349987246852500108658786915795115641100947219808255984672394850
                                                        (Real.log 1) + q11
                                                      have q13 := HeckeWeil.Money.payRight _ _ _ q12 _ (HeckeWeil.Money.payRight _ _ _ q9 _ q7)
                                                      let q14 : ℝ := Nat.cast (Param.r u)
                                                      let q15 := Real.log q14
                                                      let q16 := HeckeWeil.Money.scale 1207724575153708878978666006559926276403584288927252479976930304000000000000000000000000000000000000120772457515370887897866600655992627640358428892725248000000000000 1 + HeckeWeil.Money.scale 354918400000000000000000000 q15
                                                      let q17 := HeckeWeil.Money.NormLemma.qp 99999999999999999999 0 * q15
                                                      let q18 := HeckeWeil.Money.scale 3549184 q17
                                                      let q19 := q18 + (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966720000000000000000000000000000000000000000174224549214326151035583670882851453606979845488640000000000000000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                      let q20 := q16 + q19
                                                      let q21 := Real.log q15
                                                      let q22 := HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725248000000000000 q21
                                                      let q23 := Real.log (Real.exp q17)
                                                      let q24 := HeckeWeil.Money.scale 3549184 q23
                                                      let q25 := HeckeWeil.Money.NormLemma.qp 99 0 * q15
                                                      let q26 := Real.log q25
                                                      let q27 := HeckeWeil.Money.scale 2306969600 q26
                                                      let q28 := Real.log (q14 ^ 20000000000)
                                                      let q29 := q27 + (HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 2306969600 q28)
                                                      let q30 := q22 + q24 + q29
                                                      let q31 : ℝ := Nat.cast u.t
                                                      let q32 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q31
                                                      let q33 := Real.log q32
                                                      let q34 := HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400 q33
                                                      let q35 := Real.log q31
                                                      let q36 := HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400 q35
                                                      let q37 := q34 + q36
                                                      let q38 := HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984715349987246852500108658786915795115641100947219808255984672394850
                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q37
                                                      let q39 := q38 + (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 2306969600 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                      let q40 := q30 + q39
                                                      have q41 := HeckeWeil.Money.payLeft _ _ _ q40 _ (HeckeWeil.Money.payRight _ _ _ q20 _ q13)
                                                      have q42 := HeckeWeil.Money.payLeaf 2306969600 2306969600 q10
                                                      have q43 := HeckeWeil.Money.payRight _ _ _
                                                        (HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984715349987246852500108658786915795115641100947219808255984672394850
                                                        (Real.log 1)) _ q42
                                                      let q44 := HeckeWeil.Money.scale 0 q5
                                                      let q45 := q6 + q44
                                                      let q46 := q9 + q45
                                                      have q47 := HeckeWeil.Money.payRight _ _ _ q20 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q43)
                                                      let q48 := HeckeWeil.Money.scale 4613939200 q10
                                                      let q49 := HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984715349987246852500108658786915795115641100947219808255984672394850
                                                        (Real.log 1) + q48 + q46
                                                      let q50 := q20 + q49 + q40
                                                      have q51 := HeckeWeil.Money.payScale 3549184 650 (q20 + (q12 + q46) + q40) q50 q10 (HeckeWeil.Money.payLeft _ _ _ q40 _ q47)
                                                      have q52 := HeckeWeil.Money.payLe _ _ _ _ _ _ q41 q51 (@HeckeWeil.Money.weakenEq q5 _ (@HeckeWeil.Money.DB.powLog q3 650))
                                                      have q53 := HeckeWeil.Money.payLeft _ _ _ q49 _ (@HeckeWeil.Money.payLeft 354918400000000000000000000 _ q16 q19 q15 (@HeckeWeil.Money.payRight 354918400000000000000000000 _ _ _ q15
                                                        (@HeckeWeil.Money.payLeaf 0 354918400000000000000000000 q15)))
                                                      let q54 := HeckeWeil.Money.scale 1207724575153708878978666006559926276403584288927252479976930304000000000000000000000000000000000000120772457515370887897866600655992627640358428892725248000000000000 1 + HeckeWeil.Money.scale 0 q15
                                                      let q55 := q54 + q19 + q49
                                                      let q56 := q55 + q40
                                                      have q57 := HeckeWeil.Money.payScale 3549184 100000000000000000000 q56 q50 q15 (HeckeWeil.Money.payLeft _ _ _ q40 _ q53)
                                                      have q58 := HeckeWeil.Money.payLeft _ _ _ q49 _ (@HeckeWeil.Money.payRight 3549184 q19 _ q54 q17 (@HeckeWeil.Money.payLeft 3549184 q18 _ _ q17
                                                        (@HeckeWeil.Money.payLeaf 3549184 3549184 q17)))
                                                      have q59 := HeckeWeil.Money.payScale 3549184 1 q56 (q54 + (HeckeWeil.Money.scale 7098368 q17 + (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966720000000000000000000000000000000000000000174224549214326151035583670882851453606979845488640000000000000000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q49 + q40) q17 (HeckeWeil.Money.payLeft _ _ _ q40 _ q58)
                                                      have q60 := HeckeWeil.Money.payLe _ _ _ _ _ _ q57 q59 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulScale 99999999999999999999 0 q15))
                                                      have q61 := HeckeWeil.Money.payLeft _ _ _ q39 _ (@HeckeWeil.Money.payLeft 3549184 _ _ q29 q23 (@HeckeWeil.Money.payRight 3549184 q24 _ q22 q23
                                                        (@HeckeWeil.Money.payLeaf 3549184 3549184 q23)))
                                                      have q62 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q40 _ q58) (HeckeWeil.Money.payRight _ _ _ q55 _ q61) (HeckeWeil.Money.flipEq _ _ (Real.log_exp q17))
                                                      have q63 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 2306969600 q28)
                                                      let q64 := HeckeWeil.Money.scale 7098368 q23
                                                      let q65 := q22 + q64
                                                      have q66 := HeckeWeil.Money.payRight _ _ _ q65 _ (HeckeWeil.Money.payRight _ _ _ q27 _ q63)
                                                      have q67 := HeckeWeil.Money.payRight _ _ _ q55 _ (HeckeWeil.Money.payLeft _ _ _ q39 _ q66)
                                                      have q68 := HeckeWeil.Money.payLeft _ _ _ q49 _ (@HeckeWeil.Money.payLeft 46139392000000000000 q54 _ q19 q15 (@HeckeWeil.Money.payRight 46139392000000000000 _ _ _ q15
                                                        (@HeckeWeil.Money.payLeaf 0 46139392000000000000 q15)))
                                                      let q69 := HeckeWeil.Money.scale 0 q28
                                                      let q70 := HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q69
                                                      let q71 := q27 + q70
                                                      let q72 := q65 + q71
                                                      let q73 := q72 + q39
                                                      let q74 := HeckeWeil.Money.scale 46139392000000000000 q15
                                                      let q75 := HeckeWeil.Money.scale 1207724575153708878978666006559926276403584288927252479976930304000000000000000000000000000000000000120772457515370887897866600655992627640358428892725248000000000000 1 + q74
                                                      let q76 := q75 + q19 + q49 + q73
                                                      have q77 := HeckeWeil.Money.payScale 2306969600 20000000000 (q55 + q73) q76 q15 (HeckeWeil.Money.payLeft _ _ _ q73 _ q68)
                                                      have q78 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q14 20000000000)
                                                      have q79 := HeckeWeil.Money.payLeft _ _ _ q49 _
                                                        (@HeckeWeil.Money.payLeft 1207724575153708878978666006559926276403584288927252479976930304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q75 q19 _
                                                        (@HeckeWeil.Money.payLeft 1207724575153708878978666006559926276403584288927252479976930304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q74 _
                                                        (@HeckeWeil.Money.payLeaf 120772457515370887897866600655992627640358428892725248000000000000 1207724575153708878978666006559926276403584288927252479976930304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
                                                      let q80 := HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725248000000000000 1 + q74
                                                      let q81 := q80 + q19
                                                      let q82 := q81 + q49
                                                      let q83 := q82 + q73
                                                      have q84 := HeckeWeil.Money.payScale 120772457515370887897866600655992627640358428892725247997693030400 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q83 q76 1
                                                        (HeckeWeil.Money.payLeft _ _ _ q73 _ q79)
                                                      have q85 := HeckeWeil.Money.payLeaf 120772457515370887897866600655992627640358428892725247997693030400 120772457515370887897866600655992627640358428892725247997693030400
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                      have q86 := HeckeWeil.Money.payLeft _ _ _
                                                        (HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966720000000000000000000000000000000000000000174224549214326151035583670882851453606979845488640000000000000000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q85
                                                      have q87 := HeckeWeil.Money.payRight _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q18 _ q86)
                                                      have q88 := HeckeWeil.Money.payLeft _ _ _ q73 _ (HeckeWeil.Money.payLeft _ _ _ q49 _ q87)
                                                      have q89 := HeckeWeil.Money.payScale 120772457515370887897866600655992627640358428892725247997693030400 1 q83
                                                        (q80 + (q18 + (HeckeWeil.Money.scale 241544915030741775795733201311985255280716857785450495995386060800
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966720000000000000000000000000000000000000000174224549214326151035583670882851453606979845488640000000000000000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q49 + q73)
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q88
                                                      have q90 := HeckeWeil.Money.payLe _ _ _ _ _ _ q84 q89 (@HeckeWeil.Money.flipEq _ _
                                                        (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                      have q91 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q67 q77 q78) q90
                                                      have q92 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q52 q60) (HeckeWeil.Money.stepLL _ _ _ q62 q91)
                                                      have q93 := HeckeWeil.Money.payLeaf 120772457515370887897866600655992627640358428892725247997693030400 120772457515370887897866600655992627640358428892725247997693030400 (Real.log
                                                        (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                      have q94 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2306969600 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 3 0))) _ q93
                                                      have q95 := HeckeWeil.Money.payRight _ _ _ q72 _ (HeckeWeil.Money.payRight _ _ _ q38 _ q94)
                                                      have q96 := HeckeWeil.Money.payLe _ _ _ _ _ _ q88 (HeckeWeil.Money.payRight _ _ _ q82 _ q95) (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                      have q97 := HeckeWeil.Money.payLeaf 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984715349987246852500108658786915795115641100947219808255984672394850 120772457515370887897866600655992627640358428892725247995386060800
                                                        (Real.log 1)
                                                      have q98 := HeckeWeil.Money.payLeft _ _ _ q46 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q97)
                                                      let q99 := q38 + (HeckeWeil.Money.scale 241544915030741775795733201311985255280716857785450495995386060800 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 2306969600 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                      have q100 := HeckeWeil.Money.payLeft _ _ _ (q72 + q99) _ (HeckeWeil.Money.payRight _ _ _ q81 _ q98)
                                                      have q101 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 120772457515370887897866600655992627640358428892725247995386060800 _) q100
                                                        (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                      have q102 := HeckeWeil.Money.payRight _ _ _ q65 _ (@HeckeWeil.Money.payRight 2306969600 _ q70 q27 _ (@HeckeWeil.Money.payLeft 2306969600 _ _ q69 _
                                                        (@HeckeWeil.Money.payLeaf 0 2306969600 _)))
                                                      let q103 := HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984836122444762223388006525387571787743281459376112533503980058455650
                                                        (Real.log 1) + q48 + q46
                                                      let q104 := q81 + q103
                                                      have q105 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payLeft _ _ _ q99 _ q102)
                                                      have q106 := HeckeWeil.Money.payLeaf 2306969600 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
                                                      have q107 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q106
                                                      have q108 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241544915030741775795733201311985255280716857785450495995386060800 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q107
                                                      let q109 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q69
                                                      let q110 := q65 + (q27 + q109)
                                                      have q111 := HeckeWeil.Money.payRight _ _ _ q110 _ (HeckeWeil.Money.payRight _ _ _ q38 _ q108)
                                                      let q112 := q38 + (HeckeWeil.Money.scale 241544915030741775795733201311985255280716857785450495995386060800 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4613939200 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                      let q113 := q110 + q112
                                                      let q114 := q104 + q113
                                                      have q115 := HeckeWeil.Money.payScale 2306969600 1 (q104 + (q110 + q99)) q114 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q104 _ q111)
                                                      have q116 := HeckeWeil.Money.payLeaf 2306969600 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
                                                      have q117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4613939200 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q116
                                                      have q118 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 241544915030741775795733201311985255280716857785450495995386060800 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q117
                                                      have q119 := HeckeWeil.Money.payRight _ _ _ q110 _ (HeckeWeil.Money.payRight _ _ _ q38 _ q118)
                                                      have q120 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q115 (HeckeWeil.Money.payRight _ _ _ q104 _ q119)
                                                      have q121 := HeckeWeil.Money.payLe _ _ _ _ _ _ q105 q120 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
                                                      have q122 := HeckeWeil.Money.stepLL _ _ _ q96 (HeckeWeil.Money.stepLL _ _ _ q101 q121)
                                                      have q123 := HeckeWeil.Money.payLeaf 1742245492143261510355836708828514536069798454886399999966720000000000000000000000000000000000000000174224549214326151035583670882851453606979845488640000000000000000 4613939200
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q123
                                                      have q125 := HeckeWeil.Money.payRight _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q18 _ q124)
                                                      have q126 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q125)
                                                      let q127 := q80 + (q18 + (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966720000000000000000000000000000000000000000174224549214326151035583670882851453606979845488640000004613939200
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                      have q128 := HeckeWeil.Money.payScale 2306969600 2 q114 (q127 + q103 + q113) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q126
                                                      have q129 := HeckeWeil.Money.payLeaf 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984836122444762223388006525387571787743281459376112533503980058455650 2306969600
                                                        (Real.log 1)
                                                      have q130 := HeckeWeil.Money.payLeft _ _ _ q46 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q129)
                                                      have q131 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payRight _ _ _ q127 _ q130)
                                                      have q132 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q104 _ q119) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q128 q131) (@HeckeWeil.Money.weakenEq _ _
                                                        (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
                                                      have q133 := HeckeWeil.Money.payRight _ _ _
                                                        (HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984836122444762223388006525387571787743281459376112533503982365425250
                                                        (Real.log 1)) _ q42
                                                      have q134 := HeckeWeil.Money.payRight _ _ _ q127 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q133)
                                                      have q135 := HeckeWeil.Money.payLeft _ _ _ q45 _ (HeckeWeil.Money.payLeaf 2306969600 2306969600 q8)
                                                      let q136 := HeckeWeil.Money.scale 4613939200 q8
                                                      let q137 := HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984836122444762223388006525387571787743281459376112533503982365425250
                                                        (Real.log 1) + q11
                                                      have q138 := HeckeWeil.Money.payRight 2306969600 q46 (q136 + q45) q137 q8 q135
                                                      have q139 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payRight _ _ _ q127 _ q138)
                                                      have q140 := HeckeWeil.Money.payLeaf 2306969600 2306969600 (Real.log (Nat.cast a))
                                                      have q141 := HeckeWeil.Money.payRight _ _ _ q136 _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q140)
                                                      have q142 := HeckeWeil.Money.payRight _ _ _ q127 _ (HeckeWeil.Money.payRight _ _ _ q137 _ q141)
                                                      have q143 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q139 (HeckeWeil.Money.payLeft _ _ _ q113 _ q142)
                                                      have q149 := fun (q144 : 0 < q4) (q145 : 0 ≤ q3) => have q148 := (fun (q146 : q3 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 649 q145 q146) q144 :);
                                                        (HeckeWeil.Money.refuteLe _ _ q148 :)
                                                      have q150 := HeckeWeil.Money.Translate.npow (a * Param.D u) 650
                                                      have q151 := HeckeWeil.Money.Translate.rpowN (Nat.cast (a * Param.D u)) 650
                                                      have q152 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.nmul a (Param.D u)) (HeckeWeil.Money.NormLemma.ticomm (Nat.cast a) q2)
                                                      have q153 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q152 (HeckeWeil.Money.NormLemma.qp_nat 649)
                                                      have q154 := HeckeWeil.Money.NormLemma.tr _ _ _ q153 (HeckeWeil.Money.NormLemma.rpnat q3 649)
                                                      have q155 := HeckeWeil.Money.NormLemma.tr _ _ _ q150 (HeckeWeil.Money.NormLemma.tr _ _ _ q151 q154)
                                                      have q156 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                      have q157 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 17)
                                                      have q158 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 17
                                                      have q159 := HeckeWeil.Money.NormLemma.qp_pow 9 0 18 999999999999999999 0 rfl
                                                      have q160 := HeckeWeil.Money.NormLemma.tr _ _ _ q157 (HeckeWeil.Money.NormLemma.tr _ _ _ q158 q159)
                                                      have q161 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 18) q160
                                                      have q162 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q161
                                                      have q163 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999999999999999 0)
                                                      have q164 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 18) (HeckeWeil.Money.NormLemma.tr _ _ _ q162 q163)
                                                      have q165 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q15) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                      have q166 := HeckeWeil.Money.NormLemma.ticomm q15 (HeckeWeil.Money.NormLemma.qp 99 0)
                                                      have q167 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q164 (HeckeWeil.Money.NormLemma.tr _ _ _ q165 q166)
                                                      have q168 := HeckeWeil.Money.NormLemma.tr _ _ _ q167 (@HeckeWeil.Money.NormLemma.tr _ _ q17 (@HeckeWeil.Money.NormLemma.tiass' _ _ q15) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q15 q15
                                                        (@HeckeWeil.Money.NormLemma.qp_mul 999999999999999999 0 99 0 99999999999999999999 0 rfl) (HeckeWeil.Money.NormLemma.rr q15)))
                                                      have q169 := HeckeWeil.Money.Translate.r_le _ (mMax u) _ _ q155 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q168)
                                                      let q175 := HeckeWeil.Money.scale 0 q26
                                                      have q176 := HeckeWeil.Money.payLeft 2306969600 q175 q27 q109 q26 (HeckeWeil.Money.payLeaf 0 2306969600 q26)
                                                      have q177 := HeckeWeil.Money.payLeft _ _ _ q112 _ (HeckeWeil.Money.payRight _ _ _ q65 _ q176)
                                                      let q178 := HeckeWeil.Money.scale 4613939200 (Real.log (Nat.cast a))
                                                      let q179 := q137 + (q136 + (q178 + q44))
                                                      let q180 := q127 + q179
                                                      have q181 := HeckeWeil.Money.payLeaf 0 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
                                                      have q182 := HeckeWeil.Money.payRight 2306969600 q109 q70 q175 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) (HeckeWeil.Money.payLeft _ _ _ q69 _ q181)
                                                      let q183 := q175 + q70
                                                      have q184 := HeckeWeil.Money.payRight 2306969600 (q175 + q109) q183 q65 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) q182
                                                      have q185 := HeckeWeil.Money.payRight _ _ _ q180 _ (HeckeWeil.Money.payLeft _ _ _ q112 _ q184)
                                                      have q186 := HeckeWeil.Money.payLeft _ _ _ q183 _ (@HeckeWeil.Money.payLeft 2306969600 q22 _ q64 q21
                                                        (@HeckeWeil.Money.payLeaf 120772457515370887897866600655992627640358428892725248000000000000 2306969600 q21))
                                                      have q187 := HeckeWeil.Money.payRight _ _ _ q180 _ (HeckeWeil.Money.payLeft _ _ _ q112 _ q186)
                                                      have q193 := fun (q188 : 0 < q3) (q189 : 0 ≤ q2) => have q192 := (fun (q190 : @LE.le ℝ _ (Nat.cast a) 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q189 q190) q188 :);
                                                        (HeckeWeil.Money.refuteLe _ _ q192 :)
                                                      have q194 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q2)
                                                      have q200 := HeckeWeil.Money.payLeaf 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984594577529731481612210792186259802488000742518327083007986979364450 120772457515370887897866600655992627640358428892725247997693030400
                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                      let q201 := HeckeWeil.Money.scale 0 q35
                                                      let q202 := q34 + q201
                                                      have q203 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544915030741775795733201311985255280716857785450495995386060800 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4613939200 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q202 _ q200)
                                                      let q204 := HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725248002306969600 q21
                                                      let q205 := q204 + q64 + q183
                                                      have q206 := HeckeWeil.Money.payRight _ _ _ q180 _ (HeckeWeil.Money.payRight _ _ _ q205 _ q203)
                                                      have q207 := HeckeWeil.Money.payLeaf 0 120772457515370887897866600655992627640358428892725247997693030400 q35
                                                      have q208 := HeckeWeil.Money.payRight 120772457515370887897866600655992627640358428892725247997693030400 q202 q37
                                                        (HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984715349987246852500108658786915795115641100947219808255984672394850
                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q35 (HeckeWeil.Money.payRight _ _ _ q34 _ q207)
                                                      have q209 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544915030741775795733201311985255280716857785450495995386060800 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4613939200 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q208
                                                      have q210 := HeckeWeil.Money.payRight _ _ _ q180 _ (HeckeWeil.Money.payRight _ _ _ q205 _ q209)
                                                      have q211 := HeckeWeil.Money.payLeaf 120772457515370887897866600655992627640358428892725247997693030400 120772457515370887897866600655992627640358428892725247997693030400 q33
                                                      let q212 := HeckeWeil.Money.scale 241544915030741775795733201311985255280716857785450495995386060800 q33
                                                      have q213 := HeckeWeil.Money.payLeft 120772457515370887897866600655992627640358428892725247997693030400 q34 q212 q201 q33 q211
                                                      have q214 := HeckeWeil.Money.payRight _ _ _
                                                        (HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984594577529731481612210792186259802488000742518327083007986979364450
                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q213
                                                      have q215 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 241544915030741775795733201311985255280716857785450495995386060800 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4613939200 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q214
                                                      have q216 := HeckeWeil.Money.payRight _ _ _ q180 _ (HeckeWeil.Money.payRight _ _ _ q205 _ q215)
                                                      let q218 := HeckeWeil.Money.scale 1 q25
                                                      let q220 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q31)
                                                      have q227 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1 q25)
                                                      let q228 := HeckeWeil.Money.scale 100 q32
                                                      let q229 := q228 + HeckeWeil.Money.scale 100 q220
                                                      let q230 := HeckeWeil.Money.scale 6932 1 + (HeckeWeil.Money.scale 1 (Nat.cast a) + HeckeWeil.Money.scale 100 q15)
                                                      have q231 := HeckeWeil.Money.payRight _ _ _ q230 _ (HeckeWeil.Money.payLeft _ _ _ q229 _ q227)
                                                      let q232 := HeckeWeil.Money.scale 0 q25 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      let q233 := q232 + q229
                                                      let q234 := q230 + q233
                                                      let q235 := q218 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q236 := HeckeWeil.Money.payScale 1 1 q234 (q230 + (q235 + q229)) q25 q231
                                                      have q237 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Nat.cast a)) _ (HeckeWeil.Money.payLeaf 100 100 q15)
                                                      have q238 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6932 1) _ q237
                                                      let q239 := HeckeWeil.Money.scale 200 q15
                                                      let q240 := HeckeWeil.Money.scale 6932 1 + (HeckeWeil.Money.scale 1 (Nat.cast a) + q239)
                                                      have q241 := HeckeWeil.Money.payScale 1 100 q234 (q240 + q233) q15 (HeckeWeil.Money.payLeft _ _ _ q233 _ q238)
                                                      have q243 := HeckeWeil.Money.payRight _ _ _ q240 _ (@HeckeWeil.Money.payRight 100 _ q229 q232 q220 (@HeckeWeil.Money.payRight 100 _ _ q228 q220 (@HeckeWeil.Money.payLeaf 0 100 q220)))
                                                      let q244 := HeckeWeil.Money.scale 0 q220
                                                      have q245 := HeckeWeil.Money.payLeft _ _ _ q244 _ (HeckeWeil.Money.payLeaf 100 100 q32)
                                                      have q246 := HeckeWeil.Money.payRight _ _ _ q240 _ (HeckeWeil.Money.payRight _ _ _ q232 _ q245)
                                                      have q248 := HeckeWeil.Money.payLeft _ _ _ q239 _ (HeckeWeil.Money.payLeaf 0 1 (Nat.cast a))
                                                      have q249 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6932 1) _ q248
                                                      let q250 := HeckeWeil.Money.scale 200 q32 + q244
                                                      have q251 := HeckeWeil.Money.payLeft _ _ _ (q232 + q250) _ q249
                                                      let q253 := HeckeWeil.Money.scale 0 (Nat.cast a) + q239
                                                      let q254 := HeckeWeil.Money.scale 1 1 + q253
                                                      let q255 := q235 + q250
                                                      let q256 := q254 + q255
                                                      let q257 := HeckeWeil.Money.scale 6932 1 + q253
                                                      have q258 := HeckeWeil.Money.payScale 1 6931 q256 (q257 + q255) 1 (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 6931 _)))
                                                      have q259 := HeckeWeil.Money.payRight _ _ _ q254 _ (@HeckeWeil.Money.payLeft 10000 q235 _ q250 _ (@HeckeWeil.Money.payRight 10000 _ _ q218 _ (@HeckeWeil.Money.payLeaf 10000 10000 _)))
                                                      have q260 := HeckeWeil.Money.payScale 1 10000 q256 (q254 + (q218 + HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q250)) (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) q259
                                                      have q263 := HeckeWeil.Money.payScale 1 6932 q256 (HeckeWeil.Money.scale 6933 1 + q253 + q255) 1 (@HeckeWeil.Money.payLeft 6932 q254 _ q255 _ (@HeckeWeil.Money.payLeft 6932 _ _ q253 _
                                                        (@HeckeWeil.Money.payLeaf 1 6932 _)))
                                                      have q266 := HeckeWeil.Money.payRight _ _ _ q230 _ (@HeckeWeil.Money.payRight 100 _ q229 q235 q220 (@HeckeWeil.Money.payRight 100 q244 _ q228 q220 (@HeckeWeil.Money.payLeaf 0 100 q220)))
                                                      have q271 := fun (q217 : q218 = HeckeWeil.Money.scale 100 q15) (q219 : q220 = q32) (q221 : Nat.cast a ≤ q25) (q222 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0))) (q223 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q224 : @LE.le ℝ _ 1
                                                        (Nat.cast a)) (q225 : q15 ≤ q220) => have q242 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q236 q241 (HeckeWeil.Money.weakenEq _ _ q217) :);
                                                        have q247 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q243 q246 (HeckeWeil.Money.weakenEq _ _ q219) :); have q252 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q251
                                                        (@HeckeWeil.Money.payRight 1 _ _ _ q25 (@HeckeWeil.Money.payLeft 1 q232 q235 q250 q25 q227)) q221 :); have q261 := (HeckeWeil.Money.stepLT _ _ _ q252
                                                        (HeckeWeil.Money.payLt _ _ _ _ _ _ q258 q260 q222) :); have q262 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q242 q247) q261 :);
                                                        have q264 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q257 _ q255 _ (@HeckeWeil.Money.payLeft 1 _ _ q253 _ (@HeckeWeil.Money.payLeaf 6932 1 _)))
                                                        (HeckeWeil.Money.payLeft _ _ _ q255 _ q249) q224 :); have q265 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q260 q263 q223) q264 :);
                                                        have q267 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 q230 q240 _ q15 q238) q266 q225 :); have q270 := (fun (q226 : q32 ≤ 0) =>
                                                        have q268 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q32 _ (@HeckeWeil.Money.payRight 100 _ q255 q240 q32 (@HeckeWeil.Money.payRight 100 _ q250 q235 q32 q245))
                                                        (@HeckeWeil.Money.payZero 100 _) q226) q267 :); have q269 := (HeckeWeil.Money.stepTT _ _ _ q262 (HeckeWeil.Money.stepTL _ _ _ q265 q268) :); (HeckeWeil.Money.crash _ q269 :) :);
                                                        (HeckeWeil.Money.refuteLe _ _ q270 :)
                                                      have q272 := HeckeWeil.Money.NormLemma.ticomm q31 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q273 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                      have q274 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast a))
                                                      have q276 := HeckeWeil.Money.DB.rpPos _ q31 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                      have q277 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q31)
                                                      have q278 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q277
                                                      have q279 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q278
                                                      have q280 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q14) q279
                                                      have q281 := HeckeWeil.Money.Translate.yes _ _ q280 (Param.r_eq u)
                                                      have q282 := HeckeWeil.Money.stepTL _ _ _ q276 (HeckeWeil.Money.flipEq _ _ q281)
                                                      have q283 := HeckeWeil.Money.DB.logPosLe _ _ q282 (HeckeWeil.Money.weakenEq _ _ q281)
                                                      have q287 := HeckeWeil.Money.payLeaf 4613939200 1742245492143261510355836708828514536069798454886399999966720000000000000000000000000000000000000000174224549214326151035583670882851453606979845488640000000000000000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q288 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q287
                                                      have q289 := HeckeWeil.Money.payRight _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q18 _ q288)
                                                      let q290 := HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984594577529731481612210792186259802488000742518327083007986979364450
                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q212 + q201) + (HeckeWeil.Money.scale 241544915030741775795733201311985255280716857785450495995386060800 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4613939200 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                      let q291 := q205 + q290
                                                      have q292 := HeckeWeil.Money.payLeft _ _ _ q291 _ (HeckeWeil.Money.payLeft _ _ _ q179 _ q289)
                                                      let q293 := q18 + (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4613939200 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                      let q294 := q80 + q293 + q179 + q291
                                                      have q295 := HeckeWeil.Money.payScale 174224549214326151035583670882851453606979845488639999996672000000000000000000000000000000000000000017422454921432615103558367088285145360697984548864000000000000 10000 q294
                                                        (q180 + q291) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q292
                                                      have q296 := HeckeWeil.Money.payLeft _ _ _ q179 _
                                                        (@HeckeWeil.Money.payLeft 1207724575153708878978666006559926276403584288927252479976930304000000000000000000000000000000000000120772457515370887897866600655992627640358428892725248000000000000 q80 _ q293 _
                                                        (@HeckeWeil.Money.payLeft 1207724575153708878978666006559926276403584288927252479976930304000000000000000000000000000000000000120772457515370887897866600655992627640358428892725248000000000000 _ _ q74 _
                                                        (@HeckeWeil.Money.payLeaf 120772457515370887897866600655992627640358428892725248000000000000 1207724575153708878978666006559926276403584288927252479976930304000000000000000000000000000000000000120772457515370887897866600655992627640358428892725248000000000000 _)))
                                                      let q297 := HeckeWeil.Money.scale 1207724575153708878978666006559926276403584288927252479976930304000000000000000000000000000000000000241544915030741775795733201311985255280716857785450496000000000000 1 + q74
                                                      let q298 := q297 + q293
                                                      let q299 := q298 + q179
                                                      have q300 := HeckeWeil.Money.payScale 174224549214326151035583670882851453606979845488639999996672000000000000000000000000000000000000000017422454921432615103558367088285145360697984548864000000000000 6932 q294
                                                        (q299 + q291) 1 (HeckeWeil.Money.payLeft _ _ _ q291 _ q296)
                                                      have q301 := HeckeWeil.Money.payLt _ _ _ _ _ _ q295 q300 HeckeWeil.Money.LogConst.upper
                                                      have q302 := HeckeWeil.Money.payLeft _ _ _ q290 _ (@HeckeWeil.Money.payLeft 3549184 _ _ q183 q23 (@HeckeWeil.Money.payRight 3549184 q24 q64 q204 q23
                                                        (@HeckeWeil.Money.payLeaf 3549184 3549184 q23)))
                                                      have q303 := HeckeWeil.Money.payRight _ _ _ q178 _ (HeckeWeil.Money.payLeaf 0 3549184 q5)
                                                      have q304 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q136 _ q303)
                                                      let q305 := q204 + q24
                                                      let q306 := q305 + q183
                                                      have q307 := HeckeWeil.Money.payLeft _ _ _ (q306 + q290) _ (HeckeWeil.Money.payRight _ _ _ q298 _ q304)
                                                      let q309 := HeckeWeil.Money.scale 3549184 q5
                                                      let q310 := q298 + (q137 + (q136 + (q178 + q309)))
                                                      have q311 := HeckeWeil.Money.payRight _ _ _ q310 _ (@HeckeWeil.Money.payRight 120772457515370887897866600655992627640358428892725247997693030400 _ q290 q306 _
                                                        (@HeckeWeil.Money.payRight 120772457515370887897866600655992627640358428892725247997693030400 _ _ _ _
                                                        (@HeckeWeil.Money.payLeft 120772457515370887897866600655992627640358428892725247997693030400 _ _ _ _ q93)))
                                                      have q312 := HeckeWeil.Money.payRight _ _ _
                                                        (HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984594577529731481612210792186259802488000742518327083007986979364450
                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q212 _ q207)
                                                      have q313 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4613939200 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q312
                                                      have q314 := HeckeWeil.Money.payRight _ _ _ q310 _ (HeckeWeil.Money.payRight _ _ _ q306 _ q313)
                                                      have q315 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                        (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                      have q316 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q315
                                                      have q317 := HeckeWeil.Money.NormLemma.tr _ _ _ q316 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                      have q318 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q317
                                                      have q319 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q318) (HeckeWeil.Money.NormLemma.rr q31)
                                                      have q320 := HeckeWeil.Money.Translate.yes _ _ q319 (Param.t_big u)
                                                      have q321 := HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q320
                                                      have q322 := HeckeWeil.Money.payRight _ _ _ q298 _ (@HeckeWeil.Money.payRight 2306969600 _ _ q137 _ (@HeckeWeil.Money.payRight 2306969600 _ _ q136 _
                                                        (@HeckeWeil.Money.payLeft 2306969600 q6 q178 q309 _ q140)))
                                                      let q323 := q212 + q36
                                                      let q324 := HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984594577529731481612210792186259802488000742518327083007986979364450
                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q323 + (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4613939200 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                      have q325 := HeckeWeil.Money.payLeft _ _ _ (q306 + q324) _ q322
                                                      let q326 := q6 + q309
                                                      have q327 := HeckeWeil.Money.payRight _ _ _ (q298 + (q137 + (q136 + q326))) _ (@HeckeWeil.Money.payLeft 2306969600 q306 _ q324 q26 (@HeckeWeil.Money.payRight 2306969600 q183 q71 q305 q26
                                                        (@HeckeWeil.Money.payLeft 2306969600 q175 q27 q70 q26 (HeckeWeil.Money.payLeaf 0 2306969600 q26))))
                                                      have q331 := HeckeWeil.Money.payLeft _ _ _ (q305 + q71 + q324) _ (@HeckeWeil.Money.payRight 2306969600 _ _ q298 q8 (@HeckeWeil.Money.payRight 2306969600 _ _ q137 q8
                                                        (@HeckeWeil.Money.payLeft 2306969600 q9 q136 q326 q8 (HeckeWeil.Money.payLeaf 2306969600 2306969600 q8))))
                                                      have q337 := fun (q332 : 0 < q3) (q333 : @LE.le ℝ _ 0 (Nat.cast a)) => have q336 := (fun (q334 : q2 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q334 q333) q332 :);
                                                        (HeckeWeil.Money.refuteLe _ _ q336 :)
                                                      have q338 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast a))
                                                      have q339 := HeckeWeil.Money.Translate.rpowN (Param.X u) (100 * Param.B)
                                                      have q340 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 200000000) _ (HeckeWeil.Money.Translate.nmul 100 Param.B) (@HeckeWeil.Money.NormLemma.tr _ _ _
                                                        (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 99) (@HeckeWeil.Money.NormLemma.qp_nat 199999999))
                                                        (@HeckeWeil.Money.NormLemma.qp_mul 99 0 199999999 0 19999999999 0 rfl))
                                                      have q341 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q14) q340
                                                      have q342 := HeckeWeil.Money.NormLemma.tr _ _ _ q341 (HeckeWeil.Money.NormLemma.rpnat q14 19999999999)
                                                      have q343 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q14 (Nat.cast (OfNat.ofNat (nat_lit 100) * Param.B))) _ q339 q342
                                                      have q344 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q343
                                                      have q345 := HeckeWeil.Money.Translate.yes _ _ q344 (Param.D_real u)
                                                      have q348 := HeckeWeil.Money.payLeaf 0 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984594577529731481612210792186259802488000742518327083007986979364450
                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                      have q349 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4613939200 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q348)
                                                      let q350 := q305 + q29
                                                      let q351 := q9 + q326
                                                      let q352 := q298 + (q137 + q351)
                                                      have q353 := HeckeWeil.Money.payRight _ _ _ q352 _ (HeckeWeil.Money.payRight _ _ _ q350 _ q349)
                                                      have q354 := HeckeWeil.Money.payRight _ _ _ q298 _
                                                        (@HeckeWeil.Money.payLeft 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984594577529731481612210792186259802488000742518327083007986979364450 q137 _ q351 _
                                                        (@HeckeWeil.Money.payLeft 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984594577529731481612210792186259802488000742518327083007986979364450 _ _ q11 _
                                                        (@HeckeWeil.Money.payLeaf 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984836122444762223388006525387571787743281459376112533503982365425250 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984594577529731481612210792186259802488000742518327083007986979364450 _)))
                                                      let q355 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q323
                                                      have q356 := HeckeWeil.Money.payLeft _ _ _ (q350 + (q355 + (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4613939200 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q354
                                                      have q357 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q363 := fun (q358 : 0 < q32) (q359 : 0 ≤ q31) => have q362 := (fun (q360 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _
                                                        (HeckeWeil.Money.DB.mulBN _ _ q360 q359) q358 :); (HeckeWeil.Money.refuteLe _ _ q362 :)
                                                      have q364 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q31)
                                                      have q373 := fun (q365 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q366 : HeckeWeil.Money.scale 10000 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q368 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _
                                                        (@HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _
                                                        (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q365 :); have q369 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _
                                                        (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _
                                                        (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q366 :); have q372 := (fun (q367 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) => have q370 := (HeckeWeil.Money.stepTL _ _ _ q369
                                                        (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                        (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q367) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q368 q370) :) :); (HeckeWeil.Money.refuteLe _ _ q372 :)
                                                      have q374 := HeckeWeil.Money.protectCut _ q373 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                      have q376 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q36 _ q211)
                                                      let q377 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q37
                                                      have q378 := HeckeWeil.Money.payLeft 120772457515370887897866600655992627640358428892725247997693030400 q377 q355
                                                        (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4613939200 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) q33 q376
                                                      let q379 := q298 + (HeckeWeil.Money.scale 3484490984286523020711673417657029072139596909772799999933439999999999999999999999999999999999999969430699974493705000217317573831590231282201894439616511969344789700
                                                        (Real.log 1) + q11 + q351)
                                                      have q380 := HeckeWeil.Money.payRight _ _ _ q379 _ (HeckeWeil.Money.payRight _ _ _ q350 _ q378)
                                                      let q381 := q377 + (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4613939200 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                      have q382 := HeckeWeil.Money.payLeft _ _ _ q381 _ (@HeckeWeil.Money.payLeft 120772457515370887897866600655992627640358428892725247997693030400 q305 _ q29 q21
                                                        (@HeckeWeil.Money.payLeft 120772457515370887897866600655992627640358428892725247997693030400 q204 _ q24 q21
                                                        (@HeckeWeil.Money.payLeaf 120772457515370887897866600655992627640358428892725248002306969600 120772457515370887897866600655992627640358428892725247997693030400 q21)))
                                                      have q386 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q220) _ (HeckeWeil.Money.payLeaf 0 1 q32)
                                                      have q387 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q15) _ q386
                                                      have q388 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q32) _ (HeckeWeil.Money.payLeaf 1 1 q220)
                                                      have q389 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q15) _ q388
                                                      have q394 := fun (q383 : q220 = q32) (q384 : q220 ≤ q15) => have q390 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q387 q389 (HeckeWeil.Money.flipEq _ _ q383) :); have q393 := (fun
                                                        (q385 : q15 < q32) => have q391 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q220 q15 q389 (@HeckeWeil.Money.payLeft 1 _ _ _ q15
                                                        (@HeckeWeil.Money.payLeaf 1 1 q15)) q384) (@HeckeWeil.Money.payLt 0 _ _ _ q15 q32 (@HeckeWeil.Money.payLeft 1 _ _ _ q15 (@HeckeWeil.Money.payLeaf 1 1 q15)) q387 q385) :);
                                                        (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q390 q391) :) :); (HeckeWeil.Money.refuteLt _ _ q393 :)
                                                      have q395 := HeckeWeil.Money.DB.logPosLe _ _ q276 (HeckeWeil.Money.flipEq _ _ q281)
                                                      have q396 := HeckeWeil.Money.protectCut _ q394 (HeckeWeil.Money.DB.rpLog _ _ _ q272 q273) q395
                                                      have q400 := HeckeWeil.Money.payRight _ _ _ q298 _
                                                        (@HeckeWeil.Money.payLeft 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984715349987246852500108658786915795115641100947219808255984672394850 q12 _ q351 _
                                                        (@HeckeWeil.Money.payLeft 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984715349987246852500108658786915795115641100947219808255984672394850 _ _ q11 _
                                                        (@HeckeWeil.Money.payLeaf 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984715349987246852500108658786915795115641100947219808255984672394850 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984715349987246852500108658786915795115641100947219808255984672394850 _)))
                                                      let q401 := HeckeWeil.Money.scale 241544915030741775795733201311985255280716857785450496000000000000 q21 + q24 + q29
                                                      let q402 := q401 + q381
                                                      have q403 := HeckeWeil.Money.payLeaf 4613939200 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984715349987246852500108658786915795115641100947219808255984672394850
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q404 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q403
                                                      have q405 := HeckeWeil.Money.payRight _ _ _ q297 _ (HeckeWeil.Money.payRight _ _ _ q18 _ q404)
                                                      let q406 := q12 + q351
                                                      have q407 := HeckeWeil.Money.payLeft _ _ _ q402 _ (HeckeWeil.Money.payLeft _ _ _ q406 _ q405)
                                                      let q408 := q297 + (q18 + (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984715349987246852500108658786915795115641100947219808255989286334050
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q406
                                                      have q409 := HeckeWeil.Money.payScale 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984715349987246852500108658786915795115641100947219808255984672394850 1
                                                        (q298 + q406 + q402) (q408 + q402) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q407
                                                      have q410 := HeckeWeil.Money.payLeaf 0 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984715349987246852500108658786915795115641100947219808255984672394850
                                                        (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                      have q411 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4613939200 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q37 _ q410)
                                                      have q412 := HeckeWeil.Money.payRight _ _ _ q408 _ (HeckeWeil.Money.payRight _ _ _ q401 _ q411)
                                                      have q418 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
                                                      have q422 := fun (q413 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q414 : HeckeWeil.Money.scale 10000 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q416 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _
                                                        (@HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _
                                                        (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q413 :); have q417 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _
                                                        (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _
                                                        (@HeckeWeil.Money.payLeaf 0 13385692 _))) q414 :); have q421 := (fun (q415 : HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
                                                        have q419 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                                                        (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q418 q415 :); have q420 := (HeckeWeil.Money.stepTT _ _ _ q416 (HeckeWeil.Money.stepTL _ _ _ q417 q419) :);
                                                        (HeckeWeil.Money.crash _ q420 :) :); (HeckeWeil.Money.refuteLe _ _ q421 :)
                                                      have q423 := HeckeWeil.Money.protectCut _ q422 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                      have q424 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                        (HeckeWeil.Money.Bridge.dyadic _ _ _ q357 1) HeckeWeil.Money.DB.onePos q423
                                                      have q425 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q402 _ q400) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q409 q412) q424
                                                      let q426 := q38 + (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 4613939200 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 2306969600 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
                                                      have q427 := HeckeWeil.Money.payLeft _ _ _ q426 _ (@HeckeWeil.Money.payLeft 120772457515370887897866600655992627640358428892725248000000000000 _ _ q29 q21
                                                        (@HeckeWeil.Money.payLeft 120772457515370887897866600655992627640358428892725248000000000000 q22 _ q24 q21
                                                        (@HeckeWeil.Money.payLeaf 120772457515370887897866600655992627640358428892725248000000000000 120772457515370887897866600655992627640358428892725248000000000000 q21)))
                                                      let q428 := q18 + (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1742245492143261510355836708828514536069798454886399999966720000000000000000000000000000000000000000174224549214326151035583670882851453606979845488639999989286334050
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                      let q429 := q75 + q428 + q406
                                                      have q430 := HeckeWeil.Money.payLeaf 1207724575153708878978666006559926276403584288927252479976930304000000000000000000000000000000000000120772457515370887897866600655992627640358428892725248000000000000 120772457515370887897866600655992627640358428892725248000000000000 1
                                                      have q431 := HeckeWeil.Money.payLeft _ _ _ q428 _ (HeckeWeil.Money.payLeft _ _ _ q74 _ q430)
                                                      let q432 := q401 + q426
                                                      have q433 := HeckeWeil.Money.payLeft _ _ _ q432 _ (HeckeWeil.Money.payLeft _ _ _ q406 _ q431)
                                                      have q434 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q429 _ q427) q433
                                                      have q435 := HeckeWeil.Money.payLeaf 1742245492143261510355836708828514536069798454886399999966719999999999999999999999999999999999999984715349987246852500108658786915795115641100947219808255989286334050 15458874561967473650926924883967056337965878898268831744000000000000
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q436 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q435
                                                      have q437 := HeckeWeil.Money.payRight _ _ _ q297 _ (HeckeWeil.Money.payRight _ _ _ q18 _ q436)
                                                      have q438 := HeckeWeil.Money.payLeft _ _ _ q432 _ (HeckeWeil.Money.payLeft _ _ _ q406 _ q437)
                                                      let q439 := q408 + q432
                                                      have q440 := HeckeWeil.Money.payScale 120772457515370887897866600655992627640358428892725248000000000000 128 q439 (q297 + q428 + q406 + q432) (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) q438
                                                      have q441 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q434 (HeckeWeil.Money.payNeg _ _ _ _ q440)
                                                      let q442 := q30 + q426
                                                      have q443 := HeckeWeil.Money.payScale 354918353860608000000000000 340282366920938463463374607431768211456 (q429 + q442) q439 (q21 + 1 + -HeckeWeil.Money.scale 128 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0))) q441
                                                      have q444 := HeckeWeil.Money.payLeaf 46139392000000000000 354918353860608000000000000 q15
                                                      have q445 := HeckeWeil.Money.payRight _ _ _
                                                        (HeckeWeil.Money.scale 1207724575153708878978666006559926276403584288927252479976930304000000000000000000000000000000000000120772457515370887897866600655992627640358428892725248000000000000 1) _ q444
                                                      have q446 := HeckeWeil.Money.payLeft _ _ _ q406 _ (HeckeWeil.Money.payLeft _ _ _ q428 _ q445)
                                                      have q451 := fun (q447 : 0 < q25) => have q450 := (fun (q448 : q15 ≤ 0) => have q449 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q15) q448 :);
                                                        (HeckeWeil.Money.absurdLe _ _ q449 q447 :) :); (HeckeWeil.Money.refuteLe _ _ q450 :)
                                                      have q454 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400 (Real.log (Real.exp
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q107
                                                      have q455 := HeckeWeil.Money.payRight _ _ _ q30 _ (HeckeWeil.Money.payRight _ _ _ q38 _ q454)
                                                      let q456 := q16 + q428 + q406
                                                      let q457 := q456 + q40
                                                      have q458 := HeckeWeil.Money.payScale 563225 4096 q457 (q456 + q442) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q456 _ q455)
                                                      have q459 := HeckeWeil.Money.payLeaf 1742245492143261510355836708828514536069798454886399999966720000000000000000000000000000000000000000174224549214326151035583670882851453606979845488639999989286334050 10713665950
                                                        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                      have q460 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 120772457515370887897866600655992627640358428892725247997693030400
                                                        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q459
                                                      have q461 := HeckeWeil.Money.payRight _ _ _ q16 _ (HeckeWeil.Money.payRight _ _ _ q18 _ q460)
                                                      have q462 := HeckeWeil.Money.payLeft _ _ _ q40 _ (HeckeWeil.Money.payLeft _ _ _ q406 _ q461)
                                                      have q463 := HeckeWeil.Money.payScale 563225 19022 q457 (q20 + q406 + q40) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q462
                                                      have q464 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
                                                      have q468 := fun (q1 : ¬Nat.cast ((a * Param.D u) ^ 650) ≤ mMax u) => have q170 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q169 q1) :);
                                                        have q171 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.relax _ _ (@Real.exp_pos q17)) q170 :); have q172 := (HeckeWeil.Money.protectCut _ q149 q171
                                                        (HeckeWeil.Money.Translate.nn _ _ q152) :); have q173 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q172) :); have q174 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                        (HeckeWeil.Money.payLeft _ _ _ q113 _ q134) q143 q173 :); have q195 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.protectCut _ q193 q172 q194) (@HeckeWeil.Money.Translate.yes _ _
                                                        (@HeckeWeil.Money.Translate.r_le _ _ _ q25 (@HeckeWeil.Money.NormLemma.rr _) (HeckeWeil.Money.NormLemma.tr _ _ _ q165 q166)) hu') :); have q196 := (HeckeWeil.Money.weakenEq _ _
                                                        (HeckeWeil.Money.DB.mulLogP _ _ q195) :); have q197 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q180 _ q177)
                                                        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q185 q187) q196 :); have q198 := (HeckeWeil.Money.stepLL _ _ _ q132 (HeckeWeil.Money.stepLL _ _ _ q174 q197) :);
                                                        have q199 := (HeckeWeil.Money.stepLL _ _ _ q92 (HeckeWeil.Money.stepLL _ _ _ q122 q198) :); have q275 := (HeckeWeil.Money.Translate.unitP _ q274
                                                        (HeckeWeil.Money.protectCut _ q193 q172 q194) :); have q284 := (HeckeWeil.Money.protectCut _ q271 (HeckeWeil.Money.DB.mulScale 99 0 q15) (HeckeWeil.Money.DB.rpLog _ _ _ q272 q273)
                                                        (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ q25 (@HeckeWeil.Money.NormLemma.rr _)
                                                        (HeckeWeil.Money.NormLemma.tr _ _ _ q165 q166)) hu') HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper q275 q283 :); have q285 := (HeckeWeil.Money.flipEq _ _
                                                        (HeckeWeil.Money.DB.mulLogP _ _ q284) :); have q286 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q206 q210) q216 q285 :);
                                                        have q308 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q299 _ q302) q307 (@HeckeWeil.Money.DB.logPosLt _ q4 (@Real.exp_pos q17) q170) :);
                                                        have q328 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ q193 q172 q194) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ q25
                                                        (HeckeWeil.Money.NormLemma.rr (Nat.cast a)) (HeckeWeil.Money.NormLemma.tr _ _ _ q165 q166)) hu') :); have q329 := (HeckeWeil.Money.stepLL _ _ _
                                                        (HeckeWeil.Money.payLe _ _ _ _ _ _ q311 q314 q321) (HeckeWeil.Money.payLe _ _ _ _ _ _ q325 q327 q328) :); have q330 := (HeckeWeil.Money.stepTT _ _ _
                                                        (HeckeWeil.Money.stepLT _ _ _ q286 q301) (HeckeWeil.Money.stepTL _ _ _ q308 q329) :); have q346 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.protectCut _ q337 q172 q338)
                                                        (HeckeWeil.Money.weakenEq _ _ q345) :); have q347 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q331 (@HeckeWeil.Money.payRight 2306969600 _ _ _ q28
                                                        (@HeckeWeil.Money.payLeft 2306969600 _ _ q324 q28 (@HeckeWeil.Money.payRight 2306969600 q71 q29 q305 q28 (HeckeWeil.Money.payRight _ _ _ q27 _ q63)))) q346 :);
                                                        have q375 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q357 _ _ _ (HeckeWeil.Money.Bridge.right 1) (HeckeWeil.Money.protectCut _ q363 q284 q364) q374 :);
                                                        have q397 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q32) _ _ _ (HeckeWeil.Money.Bridge.right q15) q284 q396 :);
                                                        have q398 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q380 (HeckeWeil.Money.payRight _ _ _ q379 _ q382) q397 :); have q399 := (HeckeWeil.Money.stepTL _ _ _
                                                        (HeckeWeil.Money.payLt _ _ _ _ _ _ q353 q356 q375) q398 :); have q452 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q15) 128
                                                        (HeckeWeil.Money.protectCut _ q451 q195) :); have q453 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q443 (HeckeWeil.Money.payLeft _ _ _ q442 _ q446) q452 :);
                                                        have q465 := (HeckeWeil.Money.stepLL _ _ _ q453 (HeckeWeil.Money.payLe _ _ _ _ _ _ q458 q463 q464) :); have q466 := (HeckeWeil.Money.stepTT _ _ _
                                                        (HeckeWeil.Money.stepLT _ _ _ q347 q399) (HeckeWeil.Money.stepTL _ _ _ q425 q465) :); have q467 := (HeckeWeil.Money.stepLT _ _ _ q199 (HeckeWeil.Money.stepTT _ _ _ q330 q466) :);
                                                        (HeckeWeil.Money.crash _ q467 :)
                                                      exact byContradiction q468)⟩

variable {E : Geo} {u : Param} (c : Caliber E u)

lemma m_pos : 0 < c.m := by
  have h (k m : ℕ) (hm : m = (c.a*u.D)^k) : 0 < m :=
    hm.symm ▸ pow_pos (mul_pos c.a_pos u.D_pos) k
  exact h 650 c.m c.m_def

instance : NeZero c.m := ⟨c.m_pos.ne'⟩

variable {K : Amb} [NumberField K] [IsGalois ℚ K]
  (A : Arena E u K) {d j k : ℕ} {P : Pt}

private lemma arch15 (e : AutC) (hp : addOrderOf (u.D • P) = 15) :
    1 ≤ 15 * u.D * E.rho (.inf e) P := by
  have hg : P ∈ grid (15*u.D) := by
    rw [mem_grid, mul_smul, ← hp, addOrderOf_nsmul_eq_zero]
  have ne : P ≠ 0 := by rintro rfl; simp at hp
  simpa using E.rho_grid (.inf e) (Nat.mul_pos (by decide) u.D_pos) hg ne

private lemma fin15 {p : Nat.Primes} (e : ℂ ≃+* Cp p) (hp : addOrderOf (u.D • P) = 15) :
    E.rho (.fin e) P = 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Model.rho E.toModel (World.fin e) P
   let q3 := Real.log q2
   let q4 := Tropic.Step.one Mist.kit
   let q5 := Tropic.Op.sub Mist.kit q3 (Real.log q4)
   let q6 := Model.rho E.toModel (World.fin e) (Param.D u • P)
   let q7 := Real.log q6
   let q8 := World.loss (World.fin e) (Nat.cast (Param.D u))
   let q9 := Tropic.Op.add Mist.kit (Real.log q8) q3
   let q10 := Tropic.Op.mul Mist.kit q8 q2
   let q11 := Real.log q10
   let q12 := Tropic.Op.sub Mist.kit q9 q11
   let q13 : (Tropic.Basis Mist.kit) := { base := 21, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q3) fun h => q7))
                                            (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q8) fun h => q9) (Tropic.fork Mist.kit 6 (fun h => q12) (Tropic.fork Mist.kit 7 (fun h => q11) fun h =>
     Tropic.Op.sub Mist.kit q7 q11))) }
   have q14 := Tropic.spot_intro Mist.kit q13 1 (Real.log q4) 21 rfl rfl
   have q15 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q13 3 q7 21 rfl rfl) _ _ q14 (Mist.Rule.eq_log _ q4 (@rho_fifteen E p e _ hp))
   have q16 := Tropic.spot_intro Mist.kit q13 4 (Real.log q8) 21 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro Mist.kit q13 2 q3 21 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 5 q9 21 rfl rfl) (@Eq.refl ℝ q9)
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 0 q5 21 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro Mist.kit q13 2 q3 21 rfl rfl) (Tropic.Op.subRow Mist.kit q3 (Real.log q4))
   have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)
   have q20 := @World.loss_ultra _ (@World.instUltraComplexVFin p e) (Nat.cast (Param.D u))
   have q21 := Tropic.Lin.req _ _ _ _ q16 _ _ q14 (Mist.Rule.eq_log _ q4 q20)
   have q22 := Tropic.spot_intro Mist.kit q13 8 (Tropic.Op.sub Mist.kit q7 q11) 21 rfl rfl
   have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro Mist.kit q13 7 q11 21 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 3 q7 21 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q11)
   have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzNeg _ _ _ q21)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 q12 _ (@Tropic.spot_intro _ q13 6 q12 21 rfl rfl) q11 _ (@Tropic.spot_intro _ q13 7 q11 21 rfl rfl) q9 _
     (Tropic.spot_intro Mist.kit q13 5 q9 21 rfl rfl) (@Tropic.Op.subRow _ q9 q11))) _ q24
   have q26 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q25)
   have q27 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
   have q28 := Tropic.Lin.plus Mist.kit q13 true q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot
     (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q14 q27)
   let q31 := Tropic.Op.sub Mist.kit q2 q4
   have q32 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true q31) (Tropic.Op.leSub Mist.kit q2 q4) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ P)))
   have q35 := Mist.Rule.eq_sign _ q4 true (@rho_fifteen E p e _ hp)
   have q36 := And.left (Model.rho_basic E.toModel (World.fin e) P)
   have q42 := Mist.Rule.eq_sign _ q4 false (@rho_fifteen E p e _ hp)
   have q43 := @Iff.mp (Tropic.Good Mist.kit true false q6) (Tropic.Good Mist.kit true false q4) q42 (@And.left _ _ (@Model.rho_basic _ _ _))
   have q44 := @Iff.mpr (Tropic.Good Mist.kit true false q8) (Tropic.Good Mist.kit true false q4) (Mist.Rule.eq_sign _ q4 false q20) q43
   have q62 := fun (q1 : ¬q2 = 1) => have q34 := (fun (q30 : Tropic.Good Mist.kit true false q31) => have q33 := (@Iff.mpr (q2 = 1) (Tropic.Good Mist.kit false false q31) (Tropic.Op.eqSub Mist.kit q2 q4)
     (Tropic.Step.sign_zero _ _ q30 q32) :); (q1 q33 :) :); have q40 := (fun (q29 : Tropic.Good Mist.kit false false q8) => have q37 := (Tropic.Step.prod_sign Mist.kit q8 q2 q10 (@Eq.refl ℝ q10) true false
     (Tropic.Step.of_zero Mist.kit q8 true q29) q36 :); have q38 := (Mist.Rule.bridge_nn q6 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q10) (@Model.rho_nsmul _ _ _ P)) q37 :); have q39 := (@Iff.mp (Tropic.Good Mist.kit true true q6)
     (Tropic.Good Mist.kit true true q4) q35 q38 :); (Mist.Rule.bridge_pn q2 q4 true q34 q39 q36 :) :); have q48 := (fun (q41 : Tropic.Good Mist.kit false false q2) => have q45 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ q44
     (Tropic.Step.of_zero Mist.kit q2 true q41) :); have q46 := (Mist.Rule.bridge_nn q6 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q10) (@Model.rho_nsmul _ _ _ P)) q45 :); have q47 := (@Iff.mp (Tropic.Good Mist.kit true true q6)
     (Tropic.Good Mist.kit true true q4) q35 q46 :); (Mist.Rule.bridge_pn q2 q4 true q34 q47 q36 :) :); have q49 := (Tropic.Step.prod_nz Mist.kit q8 q2 q10 rfl q40 q48 :); have q50 := (Tropic.Step.of_zero Mist.kit q12 false
     (Mist.Rule.log_mul _ _ _ rfl q49) :); have q51 := (Tropic.Lin.ofGood Mist.kit q13 true q5 false q12 (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.spot_intro Mist.kit q13 6 q12 21 rfl rfl) q50 :); have q54 := (fun
     (q52 : Tropic.Good Mist.kit true true q6) => Mist.Rule.bridge_pn q2 q4 true q34 (@Iff.mp _ _ q35 q52) q36 :); have q55 := (Mist.Rule.bridge_lr q6 q10 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q10) (@Model.rho_nsmul _ _ _ P)) q54 :);
     have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 6)) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q22 q55) :); have q60 := (fun
     (q57 : Tropic.Good Mist.kit true true q2) => have q58 := (Mist.Rule.bridge_nn q6 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q10) (@Model.rho_nsmul _ _ _ P)) (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ q44 q57) :); have q59 := (@Iff.mp
     (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q4) q35 q58 :); (Mist.Rule.bridge_pn q2 q4 true q34 q59 q36 :) :);
     (Tropic.Lin.finish Mist.kit q13 true q5 false (Tropic.Pack.spot (Nat.pow 21 0)) (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8))
        (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))))))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q56) 0
        (@Tropic.checked _ q13 _ 21 rfl rfl) (Mist.Rule.bridge_sr q2 q4 false q34 q60) :)
   exact byContradiction q62)

variable [NeZero d]

private lemma alpha15 (hd : d ∣ u.D) (hj : Dyad j) :
    addOrderOf (u.D • ((reference A hd).packet hj).α) = 15 :=
  (Dyad.D u).fifteen ((hj.mul ((Dyad.D u).of_dvd hd)).fifteen A.b15_order)

private lemma site15 (hd : d ∣ u.D) (hj : Dyad j) (hp : P ∈ grid u.D) :
    addOrderOf (u.D • (((reference A hd).packet hj).b + d • P)) = 15 := by
  rw [smul_add, smul_comm u.D d, mem_grid.mp hp, smul_zero, add_zero]
  exact (Dyad.D u).fifteen A.b15_order

include c in
set_option maxHeartbeats 4000000 in
lemma arch_budget (hd : d ∣ u.D) (hj : Dyad j) (hp : P ∈ grid u.D) (e : AutC) :
    ((reference A hd).packet hj).Budget (.inf e) P (15 * u.D) := by
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  refine ⟨by (set_option backward.isDefEq.respectTransparency false in
              let q2 := Geo.slack E (World.inf e)
              have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 13)
              let q4 : ℝ := Nat.cast (Param.D u)
              let q5 := Real.log q2
              have q6 := HeckeWeil.Money.payLeaf 0 58970934187398635718202819467925431045324800000 q5
              let q7 : ℝ := Nat.cast (Param.r u)
              let q8 := Real.log q7
              let q9 := Real.log q8
              let q10 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 q9
              let q11 := HeckeWeil.Money.NormLemma.qp 99 0 * q8
              let q12 := Real.log q11
              let q13 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 q12
              let q14 := Real.log (q7 ^ 20000000000)
              let q15 := q13 + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 q14)
              have q16 := HeckeWeil.Money.payLeft _ _ _ q15 _ (HeckeWeil.Money.payLeft _ _ _ q10 _ q6)
              have q17 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
                (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))) _ q16
              let q18 := q2 ^ 1000
              let q19 := HeckeWeil.Money.scale 11794186837479727143640563893585086209064959999999998267 q18
              let q20 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 1 + q19
              let q21 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496000000000000000 q8
              let q22 := HeckeWeil.Money.scale 11794186837479727143640563893585086209064959999999998267 q11
              let q23 := q22 + HeckeWeil.Money.scale 230195241904842697191872020287468978646810624000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
              let q24 := q20 + (q21 + q23)
              let q25 := Real.log (HeckeWeil.Money.NormLemma.qp 14 0 * q4)
              let q26 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 q25
              let q27 := HeckeWeil.Money.scale 222646962328855671819942059395574523473009049600 (Real.log 1) + q26
              let q28 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log q4)
              let q29 := Real.log q18
              let q30 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 q29
              let q31 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0)) + (q28 + q30)
              let q32 := q27 + q31
              let q33 := q24 + q32
              let q34 := HeckeWeil.Money.scale 0 q5
              let q35 := q34 + q10
              let q36 := q35 + q15 + (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
                (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
              let q37 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 q5
              let q38 := q37 + q10 + q15 + (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
                (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
              have q39 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 1000 (q33 + q36) (q33 + q38) q5 (HeckeWeil.Money.payRight _ _ _ q33 _ q17)
              have q40 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0))) _
                (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 q30 _ q28 q29 (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 q29))
              have q41 := HeckeWeil.Money.payRight _ _ _ q24 _ (HeckeWeil.Money.payRight _ _ _ q27 _ q40)
              have q42 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q2 1000)
              have q43 := HeckeWeil.Money.payLe _ _ _ _ _ _ q39 (HeckeWeil.Money.payLeft _ _ _ q36 _ q41) q42
              have q44 := HeckeWeil.Money.payRight _ _ _ q20 _ (@HeckeWeil.Money.payRight 11794186837479727143640563893585086209064959999999998267 _ q23 q21 q11
                (@HeckeWeil.Money.payLeft 11794186837479727143640563893585086209064959999999998267 _ q22 _ q11 (@HeckeWeil.Money.payLeaf 0 11794186837479727143640563893585086209064959999999998267 q11)))
              let q45 := HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 q29
              let q46 := q28 + q45
              let q47 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0)) + q46
              let q48 := q27 + q47
              have q49 := HeckeWeil.Money.payLeft _ _ _ q36 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q44)
              let q50 := HeckeWeil.Money.scale 0 q11
              let q51 := q50 + HeckeWeil.Money.scale 230195241904842697191872020287468978646810624000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
              let q52 := q20 + (q21 + q51) + q48 + q36
              have q53 := HeckeWeil.Money.payScale 11794186837479727143640563893585086209064959999999998267 1 q52 (q24 + q48 + q36) q11 q49
              have q54 := HeckeWeil.Money.payLeft _ _ _ q48 _ (@HeckeWeil.Money.payRight 1179418683747972714364056389358508620906495999999999826700 _ _ q20 q8
                (@HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906495999999999826700 q21 _ q51 q8
                (@HeckeWeil.Money.payLeaf 1179418683747972714364056389358508620906496000000000000000 1179418683747972714364056389358508620906495999999999826700 q8)))
              let q55 := q20 + (HeckeWeil.Money.scale 2358837367495945428728112778717017241812991999999999826700 q8 + q51) + q48 + q36
              have q56 := HeckeWeil.Money.payScale 11794186837479727143640563893585086209064959999999998267 100 q52 q55 q8 (HeckeWeil.Money.payLeft _ _ _ q36 _ q54)
              have q57 := HeckeWeil.Money.payLe _ _ _ _ _ _ q53 q56 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.mulScale 99 0 q8))
              have q58 := HeckeWeil.Money.payLeft _ _ _ q48 _ (@HeckeWeil.Money.payRight 1179418683747972714364056389358508620906496000000000000000 _ _ q20 q8
                (@HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496000000000000000 _ _ q51 q8
                (@HeckeWeil.Money.payLeaf 1179418683747972714364056389358508620906495999999999826700 1179418683747972714364056389358508620906496000000000000000 q8)))
              let q59 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999826700 q8
              let q60 := q20 + (q59 + q51)
              let q61 := q60 + q48
              have q62 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800000 20000000000 (q61 + q36) q55 q8 (HeckeWeil.Money.payLeft _ _ _ q36 _ q58)
              have q63 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800000 58970934187398635718202819467925431045324800000 q14
              have q64 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q63
              have q65 := HeckeWeil.Money.payRight _ _ _ q35 _ (HeckeWeil.Money.payRight _ _ _ q13 _ q64)
              have q66 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
                (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))) _ q65
              have q67 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q7 20000000000)
              have q68 := HeckeWeil.Money.payLe _ _ _ _ _ _ q62 (HeckeWeil.Money.payRight _ _ _ q61 _ q66) q67
              have q69 := HeckeWeil.Money.payRight _ _ _ q60 _ (@HeckeWeil.Money.payLeft 117941868374797271436405638935850862090649600 _ q27 q47 _ (@HeckeWeil.Money.payLeft 117941868374797271436405638935850862090649600 _ _ q26 _
                (@HeckeWeil.Money.payLeaf 222529020460480874548505653756638672610918400000 117941868374797271436405638935850862090649600 _)))
              let q70 := HeckeWeil.Money.scale 117941868374797271436405638935850862090649600000 q14
              let q71 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q70
              have q72 := HeckeWeil.Money.payLeft _ _ _ (q35 + (q13 + q71) + (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
                (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))) _ q69
              have q73 := HeckeWeil.Money.payLe _ _ _ _ _ _ q72 (@HeckeWeil.Money.payZero 117941868374797271436405638935850862090649600 _) (HeckeWeil.Money.weakenEq _ _ Real.log_one)
              have q74 := HeckeWeil.Money.payRight _ _ _ q35 _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 _ q71 q13 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 _ _ q70 _
                (@HeckeWeil.Money.payLeaf 0 58970934187398635718202819467925431045324800 _)))
              have q75 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
                (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))) _ q74
              let q76 := HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log 1) + q26 + q47
              let q77 := q60 + q76
              have q78 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
              have q79 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q78
              have q80 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _ q79
              let q81 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q70
              let q82 := q35 + (q13 + q81)
              have q83 := HeckeWeil.Money.payRight _ _ _ q77 _ (HeckeWeil.Money.payRight _ _ _ q82 _ q80)
              let q84 := q82 + (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
              let q85 := q82 + (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log
                (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
              let q86 := q77 + q85
              have q87 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 1 (q77 + q84) q86 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q83
              have q88 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
              have q89 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q88
              have q90 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q89
              have q91 := HeckeWeil.Money.payRight _ _ _ q77 _ (HeckeWeil.Money.payRight _ _ _ q82 _ q90)
              have q92 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q77 _ q75) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q87 q91) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
              have q93 := HeckeWeil.Money.stepLL _ _ _ q68 (HeckeWeil.Money.stepLL _ _ _ q73 q92)
              have q94 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q43 q57) q93
              have q95 := HeckeWeil.Money.payRight _ _ _ q20 _ (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090649600 q51 _ q59 _ (@HeckeWeil.Money.payRight 117941868374797271436405638935850862090649600 _ _ q50 _
                (@HeckeWeil.Money.payLeaf 230195241904842697191872020287468978646810624000 117941868374797271436405638935850862090649600 _)))
              have q96 := HeckeWeil.Money.payLeft _ _ _ q85 _ (HeckeWeil.Money.payLeft _ _ _ q76 _ q95)
              let q97 := q59 + (q50 + HeckeWeil.Money.scale 230313183773217494463308425926404829508901273600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
              let q98 := q20 + q97
              have q99 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 2 q86 (q98 + q76 + q85) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q96
              have q100 := HeckeWeil.Money.payLeaf 222529020460480874548505653756638672610918400000 58970934187398635718202819467925431045324800 (Real.log 1)
              have q101 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q100)
              have q102 := HeckeWeil.Money.payLeft _ _ _ q85 _ (HeckeWeil.Money.payRight _ _ _ q98 _ q101)
              have q103 := HeckeWeil.Money.payLe _ _ _ _ _ _ q91 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q99 q102) (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
              have q104 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800000 117941868374797271436405638935850862090649600 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
              have q105 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q104
              have q106 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q105
              have q107 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q106
              let q108 := q98 + (HeckeWeil.Money.scale 222587991394668273184223856576106598041963724800 (Real.log 1) + q26 + q47)
              have q109 := HeckeWeil.Money.payRight _ _ _ q108 _ (HeckeWeil.Money.payRight _ _ _ q82 _ q107)
              let q110 := q82 + (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 59088876055773432989639225106861281907415449600 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
              have q111 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 2 (q108 + q84) (q108 + q110) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q109
              have q112 := HeckeWeil.Money.payRight _ _ _ q98 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 _ q27 q47 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 _ _ q26 _
                (@HeckeWeil.Money.payLeaf 222587991394668273184223856576106598041963724800 58970934187398635718202819467925431045324800 _)))
              have q113 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q111 (HeckeWeil.Money.payLeft _ _ _ q110 _ q112)
              have q114 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 q84 q85 _ _ (HeckeWeil.Money.payRight _ _ _ q82 _ q80)) q113 (@HeckeWeil.Money.weakenEq _ _
                (@HeckeWeil.Money.LogConst.splitLog 24 4 2 0 rfl))
              have q115 := HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090649600 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
              have q116 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q115
              have q117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q116
              have q118 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q117
              let q119 := q98 + q48
              have q120 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payRight _ _ _ q82 _ q118)
              let q121 := q82 + (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 117941868374797271436405638935850862090649600
                (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
              have q122 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800000 1 (q119 + q121) (q119 + (q82 + (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
                (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 59088876055773432989639225106861281907415449600 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
                (HeckeWeil.Money.NormLemma.qp 2 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q120
              have q123 := HeckeWeil.Money.payLeaf 0 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
              have q124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 59088876055773432989639225106861281907415449600 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q123
              have q125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q124
              have q126 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q125
              have q127 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payRight _ _ _ q82 _ q126)
              have q128 := HeckeWeil.Money.payRight _ _ _ q98 _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800000 q47 _ q27 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800000 _ _ q46 _
                (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800000 58970934187398635718202819467925431045324800000 _)))
              have q129 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q122 q127) (HeckeWeil.Money.payLeft _ _ _ q121 _ q128) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 14 4 1 2 rfl))
              have q130 := HeckeWeil.Money.payLeaf 0 58970934187398635718202819467925431045324800 q12
              let q131 := HeckeWeil.Money.scale 0 q12
              have q132 := HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 q131 q13 q81 q12 q130
              have q133 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
                (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
                (HeckeWeil.Money.NormLemma.qp 2 0))))) _ (HeckeWeil.Money.payRight _ _ _ q35 _ q132)
              let q134 := q98 + (q27 + (HeckeWeil.Money.scale 117941868374797271436405638935850862090649600000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0)) + q46))
              have q135 := HeckeWeil.Money.payLeaf 0 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
              have q136 := HeckeWeil.Money.payRight _ _ _ q131 _ (HeckeWeil.Money.payLeft _ _ _ q70 _ q135)
              let q137 := q131 + q71
              have q138 := HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 (q131 + q81) q137 q35 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) q136
              have q139 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
                (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
                (HeckeWeil.Money.NormLemma.qp 2 0))))) _ q138
              have q140 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 q9
              have q141 := HeckeWeil.Money.payLeft _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q34 _ q140)
              have q142 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
                (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
                (HeckeWeil.Money.NormLemma.qp 2 0))))) _ q141
              have q143 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q134 _ q139) (HeckeWeil.Money.payRight _ _ _ q134 _ q142)
              have q144 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q4)
              have q145 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 14 0 q4) q144
              have q146 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 14) (HeckeWeil.Money.NormLemma.rr q4)
              have q147 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q146
              have q150 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q2 1000) (@HeckeWeil.Money.NormLemma.tr _ _ q18 (@HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (HeckeWeil.Money.NormLemma.rr q2)
                (@HeckeWeil.Money.NormLemma.qp_nat 999)) (@HeckeWeil.Money.NormLemma.rpnat q2 999))
              have q151 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) (HeckeWeil.Money.NormLemma.qp_nat 99)
              have q152 := HeckeWeil.Money.NormLemma.ticomm q8 (HeckeWeil.Money.NormLemma.qp 99 0)
              have q153 := HeckeWeil.Money.Translate.r_le _ (Param.L u) _ _ q150 (HeckeWeil.Money.NormLemma.tr _ _ _ q151 q152)
              have q154 := HeckeWeil.Money.Translate.yes _ _ q153 (@slack E u c e)
              have q157 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800000 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0))
              let q158 := HeckeWeil.Money.scale 0 (Real.log q4)
              let q159 := q158 + q45
              have q160 := HeckeWeil.Money.payRight _ _ _ q27 _ (HeckeWeil.Money.payLeft _ _ _ q159 _ q157)
              let q161 := HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 q9
              let q162 := q34 + q161
              let q163 := q162 + q137
              let q164 := q163 + (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 117941868374797271436405638935850862090649600
                (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
              have q165 := HeckeWeil.Money.payLeft _ _ _ q164 _ (HeckeWeil.Money.payRight _ _ _ q98 _ q160)
              have q166 := HeckeWeil.Money.payLeaf 0 58970934187398635718202819467925431045324800000 (Real.log q4)
              have q167 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090649600000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0))) _ (HeckeWeil.Money.payLeft _ _ _ q45 _ q166)
              have q168 := HeckeWeil.Money.payRight _ _ _ q98 _ (HeckeWeil.Money.payRight _ _ _ q27 _ q167)
              have q169 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q165 (HeckeWeil.Money.payLeft _ _ _ q164 _ q168)
              have q170 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800000 58970934187398635718202819467925431045324800000 q25
              have q171 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 222646962328855671819942059395574523473009049600 (Real.log 1)) _ q170
              let q172 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0)) + q159
              have q173 := HeckeWeil.Money.payRight _ _ _ q98 _ (HeckeWeil.Money.payLeft _ _ _ q172 _ q171)
              let q174 : ℝ := Nat.cast u.t
              have q175 := HeckeWeil.Money.DB.rpPos _ q174 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
              have q176 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q174)
              have q177 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q176
              have q178 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q177
              have q179 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) q178
              have q180 := HeckeWeil.Money.Translate.yes _ _ q179 (Param.r_eq u)
              have q181 := HeckeWeil.Money.stepTL _ _ _ q175 (HeckeWeil.Money.flipEq _ _ q180)
              have q182 := HeckeWeil.Money.Translate.rpowN (Param.X u) (100 * Param.B)
              have q183 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 200000000) _ (HeckeWeil.Money.Translate.nmul 100 Param.B) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                (HeckeWeil.Money.NormLemma.qp_nat 99) (@HeckeWeil.Money.NormLemma.qp_nat 199999999)) (@HeckeWeil.Money.NormLemma.qp_mul 99 0 199999999 0 19999999999 0 rfl))
              have q184 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) q183
              have q185 := HeckeWeil.Money.NormLemma.tr _ _ _ q184 (HeckeWeil.Money.NormLemma.rpnat q7 19999999999)
              have q186 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q7 (Nat.cast (OfNat.ofNat (nat_lit 100) * Param.B))) _ q182 q185
              have q187 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q186
              have q188 := HeckeWeil.Money.Translate.yes _ _ q187 (Param.D_real u)
              have q189 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 20000000000 q181) (HeckeWeil.Money.flipEq _ _ q188)
              have q190 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 14 0 q4) q189
              have q191 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q190)
              have q192 := HeckeWeil.Money.payLe _ _ _ _ _ _ q169 (HeckeWeil.Money.payLeft _ _ _ q164 _ q173) q191
              have q195 := HeckeWeil.Money.payLeaf 0 11794186837479727143640563893585086209064959999999998267 q18
              have q196 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 1) _ q195
              let q197 := HeckeWeil.Money.scale 222646962328855671819942059395574523473009049600 (Real.log 1) + HeckeWeil.Money.scale 117941868374797271436405638935850862090649600000 q25
              let q198 := q197 + q172
              have q199 := HeckeWeil.Money.payLeft _ _ _ q198 _ (HeckeWeil.Money.payLeft _ _ _ q97 _ q196)
              have q200 := HeckeWeil.Money.payLeaf 0 11794186837479727143640563893585086209064959999999998267 q11
              have q201 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 230313183773217494463308425926404829508901273600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q200
              let q202 := HeckeWeil.Money.scale 0 q18
              let q203 := HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 1 + q202
              have q204 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q59 _ q201)
              have q205 := HeckeWeil.Money.payLeft _ _ _ q164 _ (HeckeWeil.Money.payLeft _ _ _ q198 _ q204)
              have q206 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q164 _ q199) q205 q154
              have q207 := HeckeWeil.Money.payLeaf 230228113181487259847442582274546887456037273600 85070591730234615865843651857942052864000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
              have q208 := HeckeWeil.Money.payRight _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q22 _ q207)
              have q209 := HeckeWeil.Money.payLeft _ _ _ q198 _ (HeckeWeil.Money.payRight _ _ _ q203 _ q208)
              let q210 := q59 + (q22 + HeckeWeil.Money.scale 230228113181487259847442582274546887456037273600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
              let q211 := q203 + q210 + q198 + q164
              have q212 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286400 10000 q211 (q203 + (q59 + (q22 + HeckeWeil.Money.scale 230313183773217494463308425926404829508901273600 (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0)))) + q198 + q164) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q164 _ q209)
              have q213 := HeckeWeil.Money.payLeft _ _ _ q198 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 q203 _ q210 _ (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 _ _ q202 _
                (@HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 _)))
              let q214 := HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 1 + q202
              let q215 := q214 + q210 + q198 + q164
              have q216 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286400 6932 q211 q215 1 (HeckeWeil.Money.payLeft _ _ _ q164 _ q213)
              have q217 := HeckeWeil.Money.payLt _ _ _ _ _ _ q212 q216 HeckeWeil.Money.LogConst.upper
              have q218 := HeckeWeil.Money.payLeaf 136761486046577117493298855715520545086347673600 93466627134910142354143726559026342369689600000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
              have q219 := HeckeWeil.Money.payRight _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q22 _ q218)
              have q220 := HeckeWeil.Money.payLeft _ _ _ q198 _ (HeckeWeil.Money.payRight _ _ _ q214 _ q219)
              let q221 := q214 + (q59 + (q22 + HeckeWeil.Money.scale 136761486046577117493298855715520545086347673600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q198
              let q222 := q221 + q164
              have q223 := HeckeWeil.Money.payScale 14397200729345370048389360221661482188800000 6492 q222 q215 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q164 _ q220)
              have q224 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q123
              have q225 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q224
              have q226 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q225
              have q227 := HeckeWeil.Money.payRight _ _ _ q221 _ (HeckeWeil.Money.payRight _ _ _ q163 _ q226)
              let q228 := q163 + (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 117941868374797271436405638935850862090649600
                (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
              let q229 := q221 + q228
              have q230 := HeckeWeil.Money.payScale 14397200729345370048389360221661482188800000 4096 q222 q229 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) q227
              have q231 := HeckeWeil.Money.LogConst.powBound 1 2 6492 4096 rfl
              have q232 := HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090649600 136643544178202320221862450076584694224257024000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
              have q233 := HeckeWeil.Money.payRight _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q22 _ q232)
              have q234 := HeckeWeil.Money.payLeft _ _ _ q198 _ (HeckeWeil.Money.payRight _ _ _ q214 _ q233)
              let q235 := q59 + (q22 + HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
              let q236 := q214 + q235 + q198
              let q237 := q236 + q228
              have q238 := HeckeWeil.Money.payScale 14368406327886679308292581501218159224422400 9510 q237 q229 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q228 _ q234)
              have q239 := HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090649600 58852992319023838446766413828989580183234150400 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
              have q240 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q239
              have q241 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q240
              have q242 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q241
              have q243 := HeckeWeil.Money.payRight _ _ _ q236 _ (HeckeWeil.Money.payRight _ _ _ q163 _ q242)
              let q244 := q163 + (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
              have q245 := HeckeWeil.Money.payScale 14368406327886679308292581501218159224422400 4096 q237 (q236 + q244) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q243
              have q246 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
              have q247 := HeckeWeil.Money.payLeft _ _ _ q244 _ (@HeckeWeil.Money.payLeft 11794186837479727143640563893585086209064959999999998267 _ _ q198 q18
                (@HeckeWeil.Money.payLeft 11794186837479727143640563893585086209064959999999998267 q214 _ q235 q18 (@HeckeWeil.Money.payRight 11794186837479727143640563893585086209064959999999998267 q202 q19 _ q18 q195)))
              have q252 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 q29
              have q253 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0))) _ (HeckeWeil.Money.payRight _ _ _ q158 _ q252)
              let q254 := HeckeWeil.Money.scale 117941868374797271436405638935850862090649600 1 + q19
              let q255 := q254 + q235
              have q256 := HeckeWeil.Money.payRight _ _ _ q255 _ (HeckeWeil.Money.payRight _ _ _ q197 _ q253)
              have q257 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
                (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))) _
                (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 q137 _ q162 q12 (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 q131 q13 q71 q12 q130))
              let q258 := q255 + (q197 + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0)) + (q158 + q30)))
              have q260 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0))) _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q166)
              have q261 := HeckeWeil.Money.payRight _ _ _ q255 _ (HeckeWeil.Money.payRight _ _ _ q197 _ q260)
              let q262 := q162 + q15 + (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
                (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
              have q263 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 20000000000 q181) (HeckeWeil.Money.flipEq _ _ q188)
              have q264 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800000 _ _ q258 q14 (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800000 _ _ _ q14
                (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800000 q15 _ q162 q14 (HeckeWeil.Money.payRight _ _ _ q13 _ q64)))) (HeckeWeil.Money.payLeft _ _ _ q262 _ q261) q263
              have q265 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
                (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))) _
                (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800000 q162 _ q15 q5 (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800000 q34 q37 q161 q5 q6))
              let q266 := q255 + q32
              have q269 := HeckeWeil.Money.payLeaf 0 222529020460480874548505653756638672610918400000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
              have q270 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q269
              have q271 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _ q270
              let q272 := q37 + q161 + q15
              have q273 := HeckeWeil.Money.payRight _ _ _ q266 _ (HeckeWeil.Money.payRight _ _ _ q272 _ q271)
              have q274 := HeckeWeil.Money.payLeaf 222646962328855671819942059395574523473009049600 222529020460480874548505653756638672610918400000 (Real.log 1)
              have q275 := HeckeWeil.Money.payLeft _ _ _ q31 _ (HeckeWeil.Money.payLeft _ _ _ q26 _ q274)
              let q276 := q272 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
              have q277 := HeckeWeil.Money.payLeft _ _ _ q276 _ (HeckeWeil.Money.payRight _ _ _ q255 _ q275)
              have q278 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
              let q280 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q174
              have q285 := fun (q279 : 0 < q280) (q281 : 0 ≤ q174) => have q284 := (fun (q282 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q282 q281) q279 :);
                (HeckeWeil.Money.refuteLe _ _ q284 :)
              let q287 := HeckeWeil.Money.scale 1 q11
              let q289 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q174)
              let q294 := HeckeWeil.Money.scale 1 q18 + HeckeWeil.Money.scale 100 q8
              let q295 := HeckeWeil.Money.scale 100 q280 + HeckeWeil.Money.scale 100 q289
              let q296 := q50 + q295
              let q297 := q294 + q296
              have q298 := HeckeWeil.Money.payScale 1 1 q297 (q294 + (q287 + q295)) q11 (@HeckeWeil.Money.payRight 1 _ _ _ q11 (@HeckeWeil.Money.payLeft 1 q50 q287 _ q11 (@HeckeWeil.Money.payLeaf 0 1 q11)))
              let q299 := HeckeWeil.Money.scale 200 q8
              let q300 := HeckeWeil.Money.scale 1 q18 + q299
              have q301 := HeckeWeil.Money.payScale 1 100 q297 (q300 + q296) q8 (@HeckeWeil.Money.payLeft 100 q294 _ q296 q8 (@HeckeWeil.Money.payRight 100 _ _ _ q8 (@HeckeWeil.Money.payLeaf 100 100 q8)))
              have q303 := HeckeWeil.Money.payRight _ _ _ q300 _ (@HeckeWeil.Money.payRight 100 _ q295 q50 q289 (@HeckeWeil.Money.payRight 100 _ _ _ q289 (@HeckeWeil.Money.payLeaf 0 100 q289)))
              let q304 := HeckeWeil.Money.scale 0 q289
              have q305 := HeckeWeil.Money.payLeft _ _ _ q304 _ (HeckeWeil.Money.payLeaf 100 100 q280)
              have q306 := HeckeWeil.Money.payRight _ _ _ q300 _ (HeckeWeil.Money.payRight _ _ _ q50 _ q305)
              have q308 := HeckeWeil.Money.payLeft _ _ _ q299 _ (HeckeWeil.Money.payLeaf 0 1 q18)
              let q309 := HeckeWeil.Money.scale 200 q280 + q304
              have q310 := HeckeWeil.Money.payLeft _ _ _ (q50 + q309) _ q308
              have q311 := HeckeWeil.Money.payLeft _ _ _ q309 _ (HeckeWeil.Money.payLeaf 0 1 q11)
              have q312 := HeckeWeil.Money.payRight 1 (q50 + q309) (q287 + q309) (q202 + q299) q11 q311
              have q314 := HeckeWeil.Money.payRight _ _ _ q294 _ (@HeckeWeil.Money.payRight 100 _ q295 q287 q289 (@HeckeWeil.Money.payRight 100 q304 _ _ q289 (@HeckeWeil.Money.payLeaf 0 100 q289)))
              have q320 := fun (q286 : q287 = HeckeWeil.Money.scale 100 q8) (q288 : q289 = q280) (q290 : q18 ≤ q11) (q291 : 0 < q18) (q292 : q8 ≤ q289) => have q302 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q298 q301
                (HeckeWeil.Money.weakenEq _ _ q286) :); have q307 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q303 q306 (HeckeWeil.Money.weakenEq _ _ q288) :); have q313 := (HeckeWeil.Money.stepLL _ _ _ q307
                (HeckeWeil.Money.payLe _ _ _ _ _ _ q310 q312 q290) :); have q315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 q294 q300 _ q8 (@HeckeWeil.Money.payRight 100 _ q299 _ q8
                (@HeckeWeil.Money.payLeaf 100 100 q8))) q314 q292 :); have q319 := (fun (q293 : q280 ≤ 0) => have q316 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q280 _ (@HeckeWeil.Money.payRight 100 _ _ q300 q280
                (@HeckeWeil.Money.payRight 100 _ q309 q287 q280 q305)) (@HeckeWeil.Money.payZero 100 _) q293) q315 :); have q317 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q18 (@HeckeWeil.Money.payZero 1 _)
                (@HeckeWeil.Money.payLeft 1 _ q300 _ q18 q308) q291) q316 :); have q318 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q302 q313) q317 :); (HeckeWeil.Money.crash _ q318 :) :);
                (HeckeWeil.Money.refuteLe _ _ q319 :)
              have q321 := HeckeWeil.Money.NormLemma.ticomm q174 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
              have q322 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
              have q323 := HeckeWeil.Money.DB.logPosLe _ _ q181 (HeckeWeil.Money.weakenEq _ _ q180)
              have q325 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q174)
              have q334 := fun (q326 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q327 : HeckeWeil.Money.scale 10000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q329 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
                (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q326 :);
                have q330 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _)))
                (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q327 :); have q333 := (fun (q328 : 1 ≤ Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) =>
                have q331 := (HeckeWeil.Money.stepTL _ _ _ q330 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _)) (@HeckeWeil.Money.payRight 10000 _ _ _ _
                (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q328) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q329 q331) :) :); (HeckeWeil.Money.refuteLe _ _ q333 :)
              have q335 := HeckeWeil.Money.protectCut _ q334 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
              have q337 := HeckeWeil.Money.payLeaf 117941868374797271436405638935850862090649600 222529020460480874548505653756638672610918400000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
              have q338 := HeckeWeil.Money.payRight _ _ _ q59 _ (HeckeWeil.Money.payRight _ _ _ q22 _ q337)
              have q339 := HeckeWeil.Money.payLeft _ _ _ q32 _ (HeckeWeil.Money.payRight _ _ _ q254 _ q338)
              let q340 := q254 + (q59 + (q22 + HeckeWeil.Money.scale 222646962328855671819942059395574523473009049600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q32
              have q341 := HeckeWeil.Money.payScale 222529020460480874548505653756638672610918400000 1 (q266 + q276) (q340 + q276) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q276 _ q339)
              have q342 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q341 (@HeckeWeil.Money.payRight 222529020460480874548505653756638672610918400000 q276 _ q340 _ (HeckeWeil.Money.payRight _ _ _ q272 _ q271))
              have q348 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
              have q352 := fun (q343 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q344 : HeckeWeil.Money.scale 10000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q346 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
                (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q343 :);
                have q347 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _)))
                (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q344 :); have q351 := (fun (q345 : HeckeWeil.Money.scale 2 (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q349 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q348 q345 :); have q350 := (HeckeWeil.Money.stepTT _ _ _ q346 (HeckeWeil.Money.stepTL _ _ _ q347 q349) :); (HeckeWeil.Money.crash _ q350 :) :);
                (HeckeWeil.Money.refuteLe _ _ q351 :)
              have q353 := HeckeWeil.Money.protectCut _ q352 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
              have q354 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                (HeckeWeil.Money.Bridge.dyadic _ _ _ q278 1) HeckeWeil.Money.DB.onePos q353
              have q355 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log
                (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800
                (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))) _
                (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800 _ _ q15 q9 (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800 q10 q161 q37 q9 q140))
              let q356 := q59 + q23
              let q357 := q20 + q356 + q32
              have q358 := HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800 58970934187398635718202819467925431045324800 1
              have q359 := HeckeWeil.Money.payLeft _ _ _ q356 _ (HeckeWeil.Money.payLeft _ _ _ q19 _ q358)
              let q360 := q272 + (HeckeWeil.Money.scale 222529020460480874548505653756638672610918400000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800 (Real.log
                (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log
                (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
              have q361 := HeckeWeil.Money.payLeft _ _ _ q360 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q359)
              have q362 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q357 _ q355) q361
              have q363 := HeckeWeil.Money.payRight _ _ _ q254 _ (@HeckeWeil.Money.payRight 7548279575987025371929960891894455173801574400 _ q23 q59 _ (@HeckeWeil.Money.payRight 7548279575987025371929960891894455173801574400 _ _ q22 _
                (@HeckeWeil.Money.payLeaf 222646962328855671819942059395574523473009049600 7548279575987025371929960891894455173801574400 _)))
              have q364 := HeckeWeil.Money.payLeft _ _ _ q360 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q363)
              let q365 := q340 + q360
              have q366 := HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800 128 q365 (q254 + q356 + q32 + q360) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q364
              have q367 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q362 (HeckeWeil.Money.payNeg _ _ _ _ q366)
              have q368 := HeckeWeil.Money.payScale 173300 340282366920938463463374607431768211456 (q357 + q38) q365 (q9 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q367
              have q369 := HeckeWeil.Money.payLeft _ _ _ q32 _ (@HeckeWeil.Money.payRight 173300 q356 _ q20 q8 (@HeckeWeil.Money.payLeft 173300 q59 q21 q23 q8
                (@HeckeWeil.Money.payLeaf 1179418683747972714364056389358508620906495999999999826700 173300 q8)))
              have q374 := fun (q370 : 0 < q11) => have q373 := (fun (q371 : q8 ≤ 0) => have q372 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q8) q371 :); (HeckeWeil.Money.absurdLe _ _ q372 q370 :) :);
                (HeckeWeil.Money.refuteLe _ _ q373 :)
              have q382 := fun (q1 : ¬q2 ≤ 15 * q4) => have q148 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q147 q1) :); have q149 := (HeckeWeil.Money.DB.evenPos _ 1000 (HeckeWeil.Money.stepLT _ _ _ q145 q148) :);
                have q155 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepTL _ _ _ q149 q154) :); have q156 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q134 _ q133) q143
                (HeckeWeil.Money.weakenEq _ _ q155) :); have q193 := (HeckeWeil.Money.stepLL _ _ _ q129 (HeckeWeil.Money.stepLL _ _ _ q156 q192) :); have q194 := (HeckeWeil.Money.stepLL _ _ _
                (HeckeWeil.Money.stepLL _ _ _ q103 q114) q193 :); have q248 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 11794186837479727143640563893585086209064959999999998267 _) q247 q149 :);
                have q249 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q238 q245 q246) q248 :); have q250 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q223 q230 q231) q249 :);
                have q251 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q206 q217) q250 :); have q259 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q244 _ q256)
                (HeckeWeil.Money.payRight _ _ _ q258 _ q257) (HeckeWeil.Money.DB.logPosLe _ _ q149 q154) :); have q267 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800000 _ _ q262 q25 (@HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800000 q32 _ q255 q25
                (@HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800000 q27 q197 q31 q25 q171))) (HeckeWeil.Money.payRight _ _ _ q266 _ q265) (HeckeWeil.Money.DB.logPosLt _ _ q190 q148) :);
                have q268 := (HeckeWeil.Money.stepLT _ _ _ q259 (HeckeWeil.Money.stepLT _ _ _ q264 q267) :); have q324 := (HeckeWeil.Money.protectCut _ q320 (HeckeWeil.Money.DB.mulScale 99 0 q8)
                (HeckeWeil.Money.DB.rpLog _ _ _ q321 q322) q154 q149 q323 :); have q336 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ q278 _ _ _ (HeckeWeil.Money.Bridge.right 1) (HeckeWeil.Money.protectCut _ q285 q324 q325) q335 :);
                have q375 := (HeckeWeil.Money.protectCut _ q374 (HeckeWeil.Money.stepTL _ _ _ q149 q154) :); have q376 := (HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q8) 128 q375 :);
                have q377 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q368 (HeckeWeil.Money.payLeft _ _ _ q38 _ q369) q376 :); have q378 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q277 q342 q354) q377 :);
                have q379 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q273 q277 q336) q378 :); have q380 := (HeckeWeil.Money.stepTT _ _ _ q251 (HeckeWeil.Money.stepTT _ _ _ q268 q379) :);
                have q381 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q94 q194) q380 :); (HeckeWeil.Money.crash _ q381 :)
              exact byContradiction q382), ?_, ?_, ?_, ?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 13)
     let q2 : ℝ := Nat.cast (Param.D u)
     have q3 := @congrArg _ Prop _ _ (fun _a => _a ≤ 15 * q2) (World.loss_inf e (Nat.cast d))
     let q5 := HeckeWeil.Money.scale 97048 1 + HeckeWeil.Money.scale 1 (Nat.cast d)
     let q6 := HeckeWeil.Money.scale 0 q2
     let q7 := HeckeWeil.Money.NormLemma.qp 14 0 * q2
     let q8 := HeckeWeil.Money.scale 1 q7
     let q9 := q8 + HeckeWeil.Money.scale 140000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let q10 := q6 + q9
     let q11 := q5 + q10
     have q12 := HeckeWeil.Money.payScale 1 15 q11 (q5 + (HeckeWeil.Money.scale 15 q2 + q9)) q2 (@HeckeWeil.Money.payRight 15 _ _ _ q2 (@HeckeWeil.Money.payLeft 15 _ _ _ q2 (@HeckeWeil.Money.payLeaf 0 15 q2)))
     have q13 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 140000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 1 1 q7)
     have q14 := HeckeWeil.Money.payRight _ _ _ q5 _ (HeckeWeil.Money.payRight _ _ _ q6 _ q13)
     have q15 := HeckeWeil.Money.payScale 1 1 q11 (q5 + (q6 + (HeckeWeil.Money.scale 2 q7 + HeckeWeil.Money.scale 140000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) q7 q14
     have q16 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 14 0 q2)
     have q17 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 14) (HeckeWeil.Money.NormLemma.rr q2)
     have q18 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast d)) q17
     let q21 := HeckeWeil.Money.scale 2 (Nat.cast d)
     let q22 := HeckeWeil.Money.scale 14 1 + q21
     let q23 := q22 + q10
     have q24 := HeckeWeil.Money.payScale 14 6931 q23 (HeckeWeil.Money.scale 97048 1 + q21 + q10) 1 (@HeckeWeil.Money.payLeft 97034 _ _ q10 _ (@HeckeWeil.Money.payLeft 97034 _ _ _ _ (@HeckeWeil.Money.payLeaf 14 97034 _)))
     have q25 := HeckeWeil.Money.payLeaf 140000 140000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q26 := HeckeWeil.Money.payRight 140000 q9 (q8 + HeckeWeil.Money.scale 280000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payRight _ _ _ q8 _ q25)
     have q27 := HeckeWeil.Money.payScale 14 10000 q23 (q22 + (q6 + (q8 + HeckeWeil.Money.scale 280000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payRight _ _ _ q22 _ q26)
     have q28 := HeckeWeil.Money.payLt _ _ _ _ _ _ q24 q27 HeckeWeil.Money.LogConst.lower
     have q30 := HeckeWeil.Money.payScale 14 6932 q23 (HeckeWeil.Money.scale 97062 1 + q21 + q10) 1 (@HeckeWeil.Money.payLeft 97048 q22 _ q10 _ (@HeckeWeil.Money.payLeft 97048 _ _ q21 _ (@HeckeWeil.Money.payLeaf 14 97048 _)))
     have q31 := HeckeWeil.Money.payLt _ _ _ _ _ _ q27 q30 HeckeWeil.Money.LogConst.upper
     have q32 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr q2)
     have q33 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q2)
     have q34 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 14 0 q2) q33
     have q35 := HeckeWeil.Money.Translate.n_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast d)) (HeckeWeil.Money.NormLemma.rr q2)
     have q36 := HeckeWeil.Money.Translate.yes _ _ q35 (Nat.le_of_dvd (Param.D_pos u) hd)
     have q38 := HeckeWeil.Money.payLeft _ _ _ q21 _ (HeckeWeil.Money.payLeaf 97048 14 1)
     have q39 := HeckeWeil.Money.payLeft _ _ _ q9 _ (HeckeWeil.Money.payLeaf 0 14 q2)
     have q40 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 97048 1 + q21) _ q39
     have q42 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q5 _ _ _ (@HeckeWeil.Money.payRight 1 _ q21 _ _ (@HeckeWeil.Money.payLeaf 1 1 _))) (@HeckeWeil.Money.payRight 1 _ _ q5 q2 (@HeckeWeil.Money.payLeft 1 _ _ q9 q2
       (@HeckeWeil.Money.payLeaf 14 1 q2))) q36
     have q45 := fun (q4 : ¬Nat.cast d ≤ 15 * q2) => have q19 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q18 q4) :); have q20 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q14 (@HeckeWeil.Money.payLeft 1 q5 _ q10 _
       (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _))) q19 :); have q29 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q12 q15 q16) (HeckeWeil.Money.stepTT _ _ _ q20 q28) :);
       have q37 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q34 q19) q36 :); have q41 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q10 _ q38) q40 (HeckeWeil.Money.Translate.unitP _ q32 q37) :);
       have q43 := (HeckeWeil.Money.stepTL _ _ _ q31 (HeckeWeil.Money.stepLL _ _ _ q41 q42) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q29 q43) :)
     exact Eq.mpr (id q3) (byContradiction q45))
  · (set_option backward.isDefEq.respectTransparency false in
     have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 13)
     have q2 := @congrArg _ Prop _ _ (fun _a => 1 ≤ _a * (15 * Nat.cast (Param.D u))) (World.inf_nat e d)
     let q4 : ℝ := Nat.cast (Param.D u) * Nat.cast d
     have q5 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 55454931 1) _ (HeckeWeil.Money.payLeaf 0 831823965 q4)
     let q6 := HeckeWeil.Money.NormLemma.qp 14 0 * q4
     let q7 := HeckeWeil.Money.scale 55454931 q6
     let q8 := q7 + HeckeWeil.Money.scale 80010000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let q9 : ℝ := Nat.cast u.t
     let q10 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q9
     let q11 := HeckeWeil.Money.scale 20480000 (Real.log q4)
     let q12 := Real.log (Nat.cast (Param.D u))
     let q13 := q11 + HeckeWeil.Money.scale 20480000 q12
     let q14 := HeckeWeil.Money.scale 409600000000000000 q10 + HeckeWeil.Money.scale 20480000 (Real.log 1) + q13
     have q15 := HeckeWeil.Money.payLeft _ _ _ q14 _ (HeckeWeil.Money.payLeft _ _ _ q8 _ q5)
     let q16 := Real.log (Nat.cast d)
     let q17 := Real.log q6
     let q18 := HeckeWeil.Money.scale 20480000 q17
     let q19 := HeckeWeil.Money.scale 20480000 q16 + q18
     let q20 : ℝ := Nat.cast (Param.r u)
     let q21 := Real.log (q20 ^ 20000000000)
     let q22 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0)) + HeckeWeil.Money.scale 20480000 q21
     let q23 := q19 + q22
     let q24 := Real.log q20
     let q25 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q9)
     let q26 := HeckeWeil.Money.scale 409600000000000000 q25
     let q27 := HeckeWeil.Money.scale 409600000000000000 q24 + q26 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
     let q28 := q23 + q27
     let q29 := HeckeWeil.Money.scale 0 q4
     let q30 := HeckeWeil.Money.scale 55454931 1 + q29
     let q31 := q30 + q8
     let q32 := q31 + q14 + q28
     let q33 := HeckeWeil.Money.scale 55454931 1 + HeckeWeil.Money.scale 831823965 q4 + q8
     have q34 := HeckeWeil.Money.payScale 55454931 15 q32 (q33 + q14 + q28) q4 (HeckeWeil.Money.payLeft _ _ _ q28 _ q15)
     have q35 := HeckeWeil.Money.payLeft _ _ _ q14 _ (@HeckeWeil.Money.payRight 55454931 q8 _ q30 q6 (@HeckeWeil.Money.payLeft 55454931 q7 _ _ q6 (@HeckeWeil.Money.payLeaf 55454931 55454931 q6)))
     let q36 := q30 + (HeckeWeil.Money.scale 110909862 q6 + HeckeWeil.Money.scale 80010000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let q37 := q36 + q14
     let q38 := q37 + q28
     have q39 := HeckeWeil.Money.payScale 55454931 1 q32 q38 q6 (HeckeWeil.Money.payLeft _ _ _ q28 _ q35)
     have q40 := HeckeWeil.Money.payLe _ _ _ _ _ _ q34 q39 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulScale 14 0 q4))
     have q41 := HeckeWeil.Money.payLeft _ _ _ q26 _ (HeckeWeil.Money.payLeaf 0 409600000000000000 q24)
     have q42 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q41
     have q43 := HeckeWeil.Money.payRight _ _ _ q37 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q42)
     let q44 := HeckeWeil.Money.scale 0 q24
     let q45 := q44 + q26
     let q46 := q45 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
     have q47 := HeckeWeil.Money.payScale 20480000 20000000000 (q37 + (q23 + q46)) q38 q24 q43
     have q48 := HeckeWeil.Money.payLeft _ _ _ q46 _ (@HeckeWeil.Money.payRight 20480000 q22 _ q19 q21 (@HeckeWeil.Money.payRight 20480000 _ _ _ q21 (@HeckeWeil.Money.payLeaf 20480000 20480000 q21)))
     have q49 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q20 20000000000)
     have q50 := HeckeWeil.Money.payLe _ _ _ _ _ _ q47 (HeckeWeil.Money.payRight _ _ _ q37 _ q48) q49
     have q51 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
     have q52 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q51
     let q53 := HeckeWeil.Money.scale 40960000 q21
     let q54 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0)) + q53
     let q55 := q19 + q54
     have q56 := HeckeWeil.Money.payRight _ _ _ q55 _ (HeckeWeil.Money.payRight _ _ _ q45 _ q52)
     let q57 := q45 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
     have q58 := HeckeWeil.Money.payScale 20480000 1 (q37 + (q55 + q57)) (q37 + (q55 + (q45 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 2 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q37 _ q56)
     have q59 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
     have q60 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q59
     have q61 := HeckeWeil.Money.payRight _ _ _ q55 _ (HeckeWeil.Money.payRight _ _ _ q45 _ q60)
     have q62 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q58 (HeckeWeil.Money.payRight _ _ _ q37 _ q61)
     have q63 := HeckeWeil.Money.payLeft _ _ _ q57 _ (@HeckeWeil.Money.payRight 20480000 q54 _ q19 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q53 _ (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
     have q64 := HeckeWeil.Money.payLe _ _ _ _ _ _ q62 (HeckeWeil.Money.payRight _ _ _ q37 _ q63) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 14 4 1 2 rfl))
     have q65 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 409600000000000000 q10)
     have q66 := HeckeWeil.Money.payRight _ _ _ q36 _ (HeckeWeil.Money.payLeft _ _ _ q13 _ q65)
     let q67 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0)) + q53
     let q68 := q19 + q67
     have q69 := HeckeWeil.Money.payLeaf 409600000000000000 409600000000000000 q25
     have q70 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ (HeckeWeil.Money.payRight _ _ _ q44 _ q69)
     let q71 := HeckeWeil.Money.scale 0 q10
     let q72 := q71 + HeckeWeil.Money.scale 20480000 (Real.log 1)
     let q73 := q36 + (q72 + q13)
     have q74 := HeckeWeil.Money.payRight _ _ _ q73 _ (HeckeWeil.Money.payRight _ _ _ q68 _ q70)
     have q75 := HeckeWeil.Money.NormLemma.ticomm q9 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q76 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q77 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q75 q76)
     have q78 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ (q68 + q57) _ q66) q74 q77
     have q79 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q40 q50) (HeckeWeil.Money.stepLL _ _ _ q64 q78)
     have q80 := HeckeWeil.Money.payRight _ _ _ q36 _ (@HeckeWeil.Money.payRight 20480000 _ q13 q72 q12 (@HeckeWeil.Money.payRight 20480000 _ _ q11 q12 (@HeckeWeil.Money.payLeaf 0 20480000 q12)))
     let q81 := HeckeWeil.Money.scale 0 q16 + q18
     let q82 := q44 + HeckeWeil.Money.scale 819200000000000000 q25
     let q83 := q82 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
     let q84 := q81 + q67 + q83
     have q85 := HeckeWeil.Money.payLeft _ _ _ q18 _ (HeckeWeil.Money.payLeaf 0 20480000 q16)
     have q86 := HeckeWeil.Money.payLeft _ _ _ q83 _ (HeckeWeil.Money.payLeft _ _ _ q67 _ q85)
     have q87 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q84 _ q80) (HeckeWeil.Money.payRight _ _ _ q73 _ q86)
     have q88 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log q4)
     have q89 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q12) _ q88
     have q90 := HeckeWeil.Money.payRight _ _ _ q36 _ (HeckeWeil.Money.payRight _ _ _ q72 _ q89)
     have q91 := HeckeWeil.Money.DB.rpPos _ q9 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q92 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q9)
     have q93 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q92
     have q94 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q93
     have q95 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q20) q94
     have q96 := HeckeWeil.Money.Translate.yes _ _ q95 (Param.r_eq u)
     have q97 := HeckeWeil.Money.stepTL _ _ _ q91 (HeckeWeil.Money.flipEq _ _ q96)
     have q98 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.D u))
     have q99 := HeckeWeil.Money.Translate.rpowN (Param.X u) (100 * Param.B)
     have q100 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 200000000) _ (HeckeWeil.Money.Translate.nmul 100 Param.B) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
       (@HeckeWeil.Money.NormLemma.qp_nat 99) (@HeckeWeil.Money.NormLemma.qp_nat 199999999)) (@HeckeWeil.Money.NormLemma.qp_mul 99 0 199999999 0 19999999999 0 rfl))
     have q101 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q20) q100
     have q102 := HeckeWeil.Money.NormLemma.tr _ _ _ q101 (HeckeWeil.Money.NormLemma.rpnat q20 19999999999)
     have q103 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q20 (Nat.cast (OfNat.ofNat (nat_lit 100) * Param.B))) _ q99 q102
     have q104 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.r_eq _ _ _ _ q98 q103) (Param.D_real u)
     have q105 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 20000000000 q97) (HeckeWeil.Money.flipEq _ _ q104)
     have q106 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos h1
     have q107 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q105 q106)
     have q108 := HeckeWeil.Money.payLe _ _ _ _ _ _ q87 (HeckeWeil.Money.payLeft _ _ _ q84 _ q90) (HeckeWeil.Money.flipEq _ _ q107)
     have q109 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0))
     have q110 := HeckeWeil.Money.payRight _ _ _ q81 _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q109)
     have q111 := HeckeWeil.Money.payLeft 20480000 (q81 + q54) (q81 + q67) q83 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0)) q110
     let q112 := q11 + HeckeWeil.Money.scale 0 q12
     let q113 := q72 + q112
     let q114 := q36 + q113
     have q115 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q114 _ q111) (HeckeWeil.Money.payLeft _ _ _ q84 _ q90)
     have q116 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q16) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q17)
     have q117 := HeckeWeil.Money.payLeft _ _ _ q83 _ (HeckeWeil.Money.payLeft _ _ _ q54 _ q116)
     have q118 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 14 0 q4) (HeckeWeil.Money.DB.mulPP _ _ q105 q106)
     have q119 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q118)
     have q120 := HeckeWeil.Money.payLe _ _ _ _ _ _ q115 (HeckeWeil.Money.payRight _ _ _ q114 _ q117) q119
     have q121 := HeckeWeil.Money.payLeft _ _ _ q113 _ (@HeckeWeil.Money.payRight 55454931 q8 _ q30 q6 (@HeckeWeil.Money.payLeft 55454931 q7 _ _ q6 (@HeckeWeil.Money.payLeaf 55454931 55454931 q6)))
     let q122 := HeckeWeil.Money.scale 40960000 q17
     let q123 := HeckeWeil.Money.scale 0 q16 + q122 + q54
     let q124 := q123 + q83
     have q125 := HeckeWeil.Money.payLeft _ _ _ q113 _ (@HeckeWeil.Money.payLeft 55454931 q30 _ q8 _ (@HeckeWeil.Money.payLeft 55454931 _ _ q29 _ (@HeckeWeil.Money.payLeaf 55454931 55454931 _)))
     have q126 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 14) q98
     have q127 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast d)) q126
     have q128 := HeckeWeil.Money.NormLemma.tr _ _ _ q127 (@HeckeWeil.Money.NormLemma.tr _ _ q6 (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ _ _))
     have q129 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q128
     have q132 := HeckeWeil.Money.payLeft _ _ _ q113 _ (@HeckeWeil.Money.payRight 80010000 q8 _ q30 _ (@HeckeWeil.Money.payRight 80010000 _ _ q7 _ (@HeckeWeil.Money.payLeaf 80010000 80010000 _)))
     let q133 := q31 + q113
     let q134 := q30 + (q7 + HeckeWeil.Money.scale 160020000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q113 + q124
     have q135 := HeckeWeil.Money.payScale 8001 10000 (q133 + q124) q134 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q124 _ q132)
     have q136 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 8001 6931 _ _ _ (HeckeWeil.Money.payLeft _ _ _ q124 _ q125)) q135 HeckeWeil.Money.LogConst.lower
     have q138 := HeckeWeil.Money.payLeaf 127560000 32460000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q139 := HeckeWeil.Money.payRight _ _ _ q30 _ (HeckeWeil.Money.payRight _ _ _ q7 _ q138)
     have q140 := HeckeWeil.Money.payLeft _ _ _ q124 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q139)
     let q141 := q30 + (q7 + HeckeWeil.Money.scale 127560000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q113
     let q142 := q141 + q124
     have q143 := HeckeWeil.Money.payScale 5000 6492 q142 q134 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q140
     have q144 := HeckeWeil.Money.payRight _ _ _ q141 _ (@HeckeWeil.Money.payRight 20480000 q83 _ q123 _ (@HeckeWeil.Money.payRight 20480000 _ _ q82 _ (@HeckeWeil.Money.payRight 20480000 _ _ _ _ q59)))
     let q145 := q123 + (q82 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))
     let q146 := q141 + q145
     have q147 := HeckeWeil.Money.payScale 5000 4096 q142 q146 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) q144
     have q148 := HeckeWeil.Money.LogConst.powBound 1 2 6492 4096 rfl
     have q149 := HeckeWeil.Money.payLeft _ _ _ q113 _ (@HeckeWeil.Money.payRight 47550000 q8 _ q30 _ (@HeckeWeil.Money.payRight 47550000 _ _ q7 _ (@HeckeWeil.Money.payLeaf 80010000 47550000 _)))
     let q150 := q133 + q145
     have q151 := HeckeWeil.Money.payScale 5000 9510 q150 q146 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q145 _ q149)
     have q152 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q51
     have q153 := HeckeWeil.Money.payRight _ _ _ q123 _ (HeckeWeil.Money.payRight _ _ _ q82 _ q152)
     let q154 := q82 + (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
     let q155 := q123 + q154
     have q156 := HeckeWeil.Money.payScale 5000 4096 q150 (q133 + q155) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q133 _ q153)
     have q157 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
     have q158 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q143 q147 q148) (HeckeWeil.Money.payLe _ _ _ _ _ _ q151 q156 q157)
     have q159 := HeckeWeil.Money.payRight _ _ _ q31 _ (@HeckeWeil.Money.payLeft 20480000 _ q72 q112 _ (@HeckeWeil.Money.payRight 20480000 _ _ q71 _ (@HeckeWeil.Money.payLeaf 0 20480000 _)))
     let q160 := q71 + HeckeWeil.Money.scale 0 (Real.log 1)
     let q161 := q31 + (q160 + q112)
     have q162 := HeckeWeil.Money.payRight _ _ _ q161 _ (@HeckeWeil.Money.payLeft 20480000 q123 _ q154 q16 (@HeckeWeil.Money.payLeft 20480000 _ _ q54 q16 (@HeckeWeil.Money.payLeft 20480000 _ _ q122 q16
       (HeckeWeil.Money.payLeaf 0 20480000 q16))))
     have q163 := HeckeWeil.Money.DB.logPosLe _ _ HeckeWeil.Money.DB.onePos h1
     have q164 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q155 _ q159) q162 q163
     have q165 := HeckeWeil.Money.DB.logPosLe _ _ q91 (HeckeWeil.Money.flipEq _ _ q96)
     have q166 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _
       (HeckeWeil.Money.payRight _ _ _ q44 _ q69)
     let q167 := HeckeWeil.Money.scale 20480000 q16 + q122
     let q168 := q167 + q54
     have q169 := HeckeWeil.Money.payRight _ _ _ q161 _ (HeckeWeil.Money.payRight _ _ _ q168 _ q166)
     have q170 := HeckeWeil.Money.payRight _ _ _ q161 _ (HeckeWeil.Money.payRight _ _ _ q168 _ q42)
     have q171 := HeckeWeil.Money.stepLL _ _ _ q164 (HeckeWeil.Money.payLe _ _ _ _ _ _ q169 q170 q165)
     have q172 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0))) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q21)
     have q173 := HeckeWeil.Money.payLeft _ _ _ q27 _ (HeckeWeil.Money.payRight _ _ _ q167 _ q172)
     have q174 := HeckeWeil.Money.payRight _ _ _ q11 _ (HeckeWeil.Money.payLeaf 0 20480000 q12)
     have q175 := HeckeWeil.Money.payRight _ _ _ q31 _ (HeckeWeil.Money.payRight _ _ _ q160 _ q174)
     let q176 := q167 + q22 + q27
     have q177 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 20000000000 q97) (HeckeWeil.Money.flipEq _ _ q104)
     have q178 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q161 _ q173) (HeckeWeil.Money.payLeft _ _ _ q176 _ q175) q177
     have q179 := HeckeWeil.Money.stepLT _ _ _ q178 (@HeckeWeil.Money.payLt 831823964 _ _ _ _ q4 (@HeckeWeil.Money.payZero 831823965 _) (@HeckeWeil.Money.payLeft 831823965 _ _ q176 q4 (@HeckeWeil.Money.payLeft 831823965 q31 q33 _ q4
       (HeckeWeil.Money.payLeft _ _ _ q8 _ q5))) (HeckeWeil.Money.DB.mulPP _ _ q105 q106))
     let q180 := q160 + q13
     have q181 := HeckeWeil.Money.payRight _ _ _ (q33 + q180) _ (@HeckeWeil.Money.payLeft 20480000 q23 _ q27 q17 (@HeckeWeil.Money.payLeft 20480000 q19 q167 q22 q17 (@HeckeWeil.Money.payRight 20480000 q18 q122 _ q17
       (HeckeWeil.Money.payLeaf 20480000 20480000 q17))))
     have q182 := HeckeWeil.Money.payRight _ _ _ q71 _ (HeckeWeil.Money.payLeaf 0 20480000 (Real.log 1))
     have q183 := HeckeWeil.Money.payRight _ _ _ q33 _ (HeckeWeil.Money.payLeft _ _ _ q13 _ q182)
     let q190 := HeckeWeil.Money.scale 6931 1 + q29
     let q191 := HeckeWeil.Money.scale 6931 q6
     let q192 := q191 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let q193 := q190 + q192
     let q194 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 103965 q4
     let q195 := q194 + q192
     have q196 := HeckeWeil.Money.payScale 6931 15 q193 q195 q4 (@HeckeWeil.Money.payLeft 103965 _ _ _ q4 (@HeckeWeil.Money.payRight 103965 q29 _ _ q4 (@HeckeWeil.Money.payLeaf 0 103965 q4)))
     have q197 := HeckeWeil.Money.payScale 6931 1 q193 (q190 + (HeckeWeil.Money.scale 13862 q6 + HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q6 (@HeckeWeil.Money.payRight 6931 q192 _ q190 q6
       (@HeckeWeil.Money.payLeft 6931 q191 _ _ q6 (@HeckeWeil.Money.payLeaf 6931 6931 q6)))
     have q200 := HeckeWeil.Money.payScale 1 6931 q193 (HeckeWeil.Money.scale 13862 1 + q29 + q192) 1 (@HeckeWeil.Money.payLeft 6931 q190 _ q192 _ (@HeckeWeil.Money.payLeft 6931 _ _ q29 _ (@HeckeWeil.Money.payLeaf 6931 6931 _)))
     let q201 := q191 + HeckeWeil.Money.scale 20000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let q202 := q190 + q201
     have q203 := HeckeWeil.Money.payScale 1 10000 q193 q202 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payRight 10000 q192 _ q190 _ (@HeckeWeil.Money.payRight 10000 _ _ q191 _ (@HeckeWeil.Money.payLeaf 10000 10000 _)))
     have q204 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeaf 0 103965 q4)
     have q206 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q207 := HeckeWeil.Money.payRight _ _ _ q194 _ (HeckeWeil.Money.payRight _ _ _ q191 _ q206)
     have q212 := fun (q185 : HeckeWeil.Money.scale 1 q6 = HeckeWeil.Money.scale 15 q4) (q186 : q6 < 1) (q187 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q188 : 0 < q4) =>
       have q198 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q196 q197 (@HeckeWeil.Money.flipEq _ _ q185) :); have q199 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 6931 q192 _ q190 q6
       (@HeckeWeil.Money.payLeft 6931 q191 _ _ q6 (@HeckeWeil.Money.payLeaf 6931 6931 q6))) (@HeckeWeil.Money.payLeft 6931 q190 _ q192 _ (@HeckeWeil.Money.payLeft 6931 _ _ q29 _ (@HeckeWeil.Money.payLeaf 6931 6931 _))) q186 :);
       have q205 := (HeckeWeil.Money.payLt 103964 q202 q202 (q194 + q201) 0 q4 (HeckeWeil.Money.payZero 103965 q202) (HeckeWeil.Money.payLeft _ _ _ q201 _ q204) q188 :); have q211 := (fun (q189 : Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q208 := (HeckeWeil.Money.payLe 10000 (q194 + q201) q195 q195 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) 0 q207 (HeckeWeil.Money.payZero 10000 q195) q189 :);
       have q209 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q200 q203 q187) (HeckeWeil.Money.stepTL _ _ _ q205 q208) :); have q210 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q198 q199) q209 :);
       (HeckeWeil.Money.crash _ q210 :) :); (HeckeWeil.Money.refuteLe _ _ q211 :)
     have q214 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q215 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q216 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q215
     have q217 := HeckeWeil.Money.NormLemma.tr _ _ _ q216 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q218 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q217
     have q219 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q218) (HeckeWeil.Money.NormLemma.rr q9)
     have q220 := HeckeWeil.Money.Translate.yes _ _ q219 (Param.t_big u)
     have q221 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q220
     have q226 := fun (q3 : @Not (@LE.le ℝ _ 1 (Nat.cast d * (15 * Nat.cast (Param.D u))))) => have q130 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q129 q3) :); have q131 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ q124 _ q121) (HeckeWeil.Money.payLeft _ _ _ q124 _ q125) q130 :); have q137 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q108 q120) (HeckeWeil.Money.stepTT _ _ _ q131 q136) :);
       have q184 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q181 (HeckeWeil.Money.payLeft _ _ _ q28 _ q183) (HeckeWeil.Money.DB.logPosLt _ _ q118 q130) :); have q213 := (HeckeWeil.Money.protectCut _ q212
       (HeckeWeil.Money.DB.mulScale 14 0 q4) q130 HeckeWeil.Money.LogConst.lower (HeckeWeil.Money.DB.mulPP _ _ q105 q106) :); have q222 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 409600000000000000 _)
       (@HeckeWeil.Money.payLeft 409600000000000000 _ _ q28 q10 (@HeckeWeil.Money.payRight 409600000000000000 _ q14 q33 q10 (HeckeWeil.Money.payLeft _ _ _ q13 _ q65))) (HeckeWeil.Money.DB.mulPP _ _ q213 q221) :);
       have q223 := (HeckeWeil.Money.stepTT _ _ _ q179 (HeckeWeil.Money.stepTT _ _ _ q184 q222) :); have q224 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q158 q171) q223 :); have q225 := (HeckeWeil.Money.stepTT _ _ _
       (HeckeWeil.Money.stepLT _ _ _ q79 q137) q224 :); (HeckeWeil.Money.crash _ q225 :)
     exact Eq.mpr (id q2) (byContradiction q226))
  · rw [mul_comm]; exact arch15 e (alpha15 A hd hj)
  · rw [mul_comm]; exact arch15 e (site15 A hd hj hp)

set_option maxHeartbeats 4000000 in
lemma finite_budget (hd : d ∣ u.D) (hj : Dyad j) (hp : P ∈ grid u.D)
    {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    ∃ M, ((reference A hd).packet hj).Budget (.fin e) P M ∧
      M ^ 650 * (World.fin e).v c.m ≤ 1 := by
  let w := World.fin e
  have ha := w.v_nat_both c.a c.a_pos.ne'
  have hD := w.v_nat_both u.D u.D_pos.ne'
  have hs : E.slack (.fin e) ≤ ((World.fin e).v c.a * (World.fin e).v u.D)⁻¹ := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Geo.slack E (World.fin e)
     let q3 := DFunLike.coe (World.v (World.fin e)) (Nat.cast c.a)
     let q4 := DFunLike.coe (World.v (World.fin e)) (Nat.cast (Param.D u))
     let q5 : ℝ := Tropic.Op.mul Mist.kit q3 q4
     let q6 : ℝ := Tropic.Op.inv Mist.kit q5
     let q7 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)
     let q8 : ℝ := Tropic.Op.mul Mist.kit q3 q2
     let q9 : ℝ := Tropic.Step.one Mist.kit
     have q10 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q7)
       fun h => Real.log q2) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q9)))) }) 0
       (Real.log q3) 33 rfl rfl
     have q11 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q7)
       fun h => Real.log q2) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q9)))) }) 1
       (Real.log q4) 33 rfl rfl
     have q12 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q7)
       fun h => Real.log q2) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q9)))) }) 2
       (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) 33 rfl rfl
     have q13 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4))
     have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 33 rfl rfl) _ _ q12 (@Tropic.Op.subRow _ _ _))
     have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q13) _ q14
     have q16 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q7)
       fun h => Real.log q2) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q9)))) }) 5
       (Real.log q6) 33 rfl rfl
     have q17 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q7)
       fun h => Real.log q2) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q9)))) }) 4
       (Real.log q5) 33 rfl rfl
     have q18 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q7)
       fun h => Real.log q2) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q9)))) }) 6
       (Tropic.Step.zero Mist.kit) 33 rfl rfl
     have q19 := Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 (Mist.Rule.log_inv q5)
     have q20 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q7)
       fun h => Real.log q2) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q4)
       (Real.log q9)))) }) 7 q7 33 rfl rfl
     have q21 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q7)
       fun h => Real.log q2) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q9)))) }) 8
       (Real.log q2) 33 rfl rfl
     have q22 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q6)
     have q23 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q16 _ _ q21 q22)
     have q24 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q23)
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ q10 _ _ q21 _ _ (@Tropic.spot_intro _ _ 9 _ 33 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 10 _ 33 rfl rfl) _ _
       (@Tropic.spot_intro _ _ 11 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 9 _ 33 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q26 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q7)
       fun h => Real.log q2) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q9)))) }) 12
       (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) 33 rfl rfl
     have q27 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q7)
       fun h => Real.log q2) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q9)))) }) 13
       (Real.log q9) 33 rfl rfl
     have q28 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q7)
       fun h => Real.log q2) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q9)))) }) 11
       (Real.log q8) 33 rfl rfl
     have q29 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q9)
     have q30 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q7)
       fun h => Real.log q2) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q9)))) }) 14
       (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q9)) 33 rfl rfl
     have q31 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q9)
     have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q26 _ _ q27 _ _ q28 q29) _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q27 _ _ q11 q31)
     have q33 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q32)
     have q35 := @Eq.refl ℝ (Tropic.Op.inv Mist.kit (@Nat.cast Real Real.instNatCast (@a E u c)))
     have q36 := Tropic.Step.inv_good ((Mist.kit : Tropic.Kit) :) (((Nat.cast c.a) : ℝ) :) (((Tropic.Op.inv Mist.kit (@Nat.cast Real Real.instNatCast (@a E u c))) : Mist.kit.K) :) q35 ((true : Bool) :) ((true : Bool) :)
     have q37 := Tropic.Op.leSub Mist.kit (Tropic.Op.inv Mist.kit (@Nat.cast Real Real.instNatCast (@a E u c))) q3
     have q38 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Op.inv Mist.kit (@Nat.cast Real Real.instNatCast (@a E u c))) q3)) q37 (@And.left _ _ (@And.right _ _ ha))
     have q40 := Tropic.Op.leSub ((Mist.kit : Tropic.Kit) :) ((q9 : Mist.kit.K) :) (((Nat.cast c.a) : ℝ) :)
     have q41 := @Iff.mp (@LE.le ℝ _ 1 (Nat.cast c.a)) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 (@Nat.cast Real Real.instNatCast (@a E u c)))) q40 (@And.left _ _ ha)
     have q43 := fun (q34 : Tropic.Good Mist.kit false false q3) => have q39 := (Mist.Rule.bridge_nn (Tropic.Op.inv Mist.kit (@Nat.cast Real Real.instNatCast (@a E u c))) q3 true q38 (Tropic.Step.of_zero Mist.kit q3 true q34) :);
       have q42 := (Mist.Rule.bridge_nn q9 (Nat.cast c.a) true q41 (Iff.mp q36 q39) :); (Tropic.Step.pos_one _ q42 :)
     let q45 : ℝ := Tropic.Op.inv Mist.kit (@Nat.cast Real Real.instNatCast (Param.D u))
     have q46 := @Eq.refl ℝ q45
     have q47 := Tropic.Step.inv_good ((Mist.kit : Tropic.Kit) :) (((Nat.cast (Param.D u)) : ℝ) :) ((q45 : Mist.kit.K) :) q46 ((true : Bool) :) ((true : Bool) :)
     have q48 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q45 q4)) (Tropic.Op.leSub Mist.kit q45 q4) (@And.left _ _ (@And.right _ _ hD))
     have q50 := Tropic.Op.leSub ((Mist.kit : Tropic.Kit) :) ((q9 : Mist.kit.K) :) (((Nat.cast (Param.D u)) : ℝ) :)
     have q51 := @Iff.mp (@LE.le ℝ _ 1 (Nat.cast (Param.D u))) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 (@Nat.cast Real Real.instNatCast (Param.D u)))) q50 (@And.left _ _ hD)
     have q53 := fun (q44 : Tropic.Good Mist.kit false false q4) => have q49 := (Mist.Rule.bridge_nn q45 q4 true q48 (Tropic.Step.of_zero Mist.kit q4 true q44) :); have q52 := (Mist.Rule.bridge_nn q9 (Nat.cast (Param.D u)) true q51
       (Iff.mp q47 q49) :); (Tropic.Step.pos_one _ q52 :)
     have q54 := Tropic.Step.prod_nz Mist.kit q3 q4 q5 rfl q43 q53
     have q55 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) false (Mist.Rule.log_mul _ _ _ rfl q54)
     have q56 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q7)
       fun h => Real.log q2) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q9)))) }) 3
       (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) 33 rfl rfl
     have q57 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q58 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q18 q57) (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q56 q55)
     have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q33) _ q58
     have q64 := Tropic.Step.inv_good Mist.kit q5 q6 (@Eq.refl ℝ q6) true false
     have q65 := Tropic.Step.prod_sign Mist.kit q3 q4 q5 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q70 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q7)
       fun h => Real.log q2) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q9)))) }) 10
       (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8)) 33 rfl rfl
     have q71 := Tropic.Step.of_zero Mist.kit (Real.log q9) true Real.log_one
     have q72 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q27 q71) 2
     have q77 := @Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin p e) (Param.D u)
     have q78 := @Iff.mp (DFunLike.coe (World.v (World.fin e)) (Nat.cast (Param.D u)) ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q9)) (Tropic.Op.leSub Mist.kit q4 q9) q77
     have q79 := @Mist.Abs.basic ℂ Complex.instField (World.v (World.fin e)) (Nat.cast (Param.D u))
     have q81 := fun (q76 : ¬Tropic.Good Mist.kit true false q9) => Mist.Rule.bridge_np q4 q9 true q78 q76 (And.left q79)
     have q82 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q2)) (Tropic.Op.leSub Mist.kit q9 q2) (@And.left _ _ (@Geo.slack_basic E _))
     have q84 := fun (q75 : ¬Tropic.Good Mist.kit true false q2) => Mist.Rule.bridge_np q9 q2 true q82 q75 (byContradiction q81)
     have q85 := Tropic.Step.prod_sign _ q3 _ q8 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (byContradiction q84)
     have q88 := @Iff.mp (q3 * q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q9)) (Tropic.Op.leSub Mist.kit q8 q9) (@fin E u c p e)
     have q93 := fun (q90 : Tropic.Good Mist.kit true true q4) => have q91 := (Iff.mp q47 (Mist.Rule.bridge_nn q45 q4 true q48 q90) :); have q92 := (Mist.Rule.bridge_nn q9 (Nat.cast (Param.D u)) true q51 q91 :);
       (Tropic.Step.pos_one _ q92 :)
     have q94 := Tropic.Lin.ofGood _ _ true q7 true _ _ q30 (Mist.Rule.bridge_lr q4 q9 false q78 q93)
     have q98 := Tropic.Step.inv_good Mist.kit q5 q6 (@Eq.refl ℝ q6) false false
     have q101 := fun (q97 : Tropic.Good Mist.kit true true q6) => have q99 := (Iff.mp q98 (Tropic.Step.sign_zero _ _ (Iff.mpr q64 q65) q97) :); (Tropic.Step.prod_nz Mist.kit q3 q4 q5 (@Eq.refl ℝ q5) q43 q53 q99 :)
     have q103 := fun (q1 : ¬q2 ≤ (q3 * q4)⁻¹) => have q63 := (fun (q61 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) => have q62 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6))
       (Tropic.Op.leSub Mist.kit q2 q6) q61 :); (q1 q62 :) :); have q67 := (fun (q60 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_pn q2 q6 false q63 (Iff.mpr q64 q65) (Tropic.Step.of_zero Mist.kit q2 true q60) :);
       have q68 := (Tropic.Step.prod_nz Mist.kit q3 q2 q8 rfl q43 q67 :); have q69 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8)) true
       (Mist.Rule.log_mul _ _ _ rfl q68) :); have q73 := (Tropic.Lin.plus _ _ _ _ _ q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q70 q69) :); have q87 := (fun
       (q74 : Tropic.Good Mist.kit true true q8) => Tropic.Step.prod_nz Mist.kit q3 q2 q8 rfl q43 q67 (Tropic.Step.sign_zero _ _ q85 q74) :); have q89 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q26
       (Mist.Rule.bridge_lr q8 q9 false q88 q87) :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) q89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) q94 :);
       have q96 := (Tropic.Lin.plus _ _ _ _ _ q59 _ (Tropic.Lin.plus _ _ _ _ _ q73 _ q95) :);
       (Tropic.Lin.finish Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                        (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h => Real.log q5)
                                        (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q7) fun h => Real.log q2)
          (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q2)) (Real.log q8))) (Tropic.fork Mist.kit 12
          (Tropic.fork Mist.kit 11 (fun h => Real.log q8) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q9)) (Tropic.fork Mist.kit 13 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q4)
          (Real.log q9)))) }) true q7 true (Tropic.Pack.spot (Nat.pow 33 7)) (@Tropic.spot_intro _ _ 7 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
          (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 33 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 33 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14))
          (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 33 14)))))) q96 0 (@Tropic.checked _ _ _ 33 rfl rfl) (Mist.Rule.bridge_s q2 q6 false q63 q101) :)
     exact byContradiction q103)
  refine ⟨_,⟨hs, by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := World.loss (World.fin e) (Nat.cast d)
                     let q3 := DFunLike.coe (World.v (World.fin e)) (Nat.cast c.a)
                     let q4 := DFunLike.coe (World.v (World.fin e)) (Nat.cast (Param.D u))
                     let q5 := Real.log q3
                     let q6 := Real.log q4
                     let q7 := Tropic.Op.add Mist.kit q5 q6
                     let q8 := Tropic.Op.mul Mist.kit q3 q4
                     let q9 := Real.log q8
                     let q10 := Tropic.Op.sub Mist.kit q7 q9
                     let q11 := Tropic.Op.inv Mist.kit q8
                     let q12 := Real.log q11
                     let q13 := Real.log q2
                     let q14 := Tropic.Op.sub Mist.kit q13 q12
                     let q15 := Tropic.Step.one Mist.kit
                     let q16 : (Tropic.Basis Mist.kit) := { base := 29, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => q6) fun h => q7)) (Tropic.fork Mist.kit 3
                                                              (fun h => q10) (Tropic.fork Mist.kit 4 (fun h => q9) fun h => q12))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7
                       (fun h => q14) fun h => q13)) (Tropic.fork Mist.kit 9 (fun h => Real.log q15) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit q5 (Real.log q15)) fun h => Tropic.Op.sub Mist.kit q6 (Real.log q15)))) }
                     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q16 3 q10 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 4 q9 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 2 q7 29 rfl rfl)
                       (Tropic.Op.subRow Mist.kit q7 q9)
                     have q18 := Tropic.spot_intro Mist.kit q16 6 (Tropic.Step.zero Mist.kit) 29 rfl rfl
                     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q16 5 q12 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 4 q9 29 rfl rfl) _ _ q18 (Mist.Rule.log_inv q8)
                     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q19
                     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 29 rfl rfl) rfl) _ q20
                     have q22 := Tropic.spot_intro Mist.kit q16 9 (Real.log q15) 29 rfl rfl
                     have q23 := @World.loss_ultra _ (@World.instUltraComplexVFin p e) (Nat.cast d)
                     have q24 := Tropic.Lin.req Mist.kit q16 q13 (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.spot_intro Mist.kit q16 8 q13 29 rfl rfl) (Real.log q15) (Tropic.Pack.spot (Nat.pow 29 9)) q22 (Mist.Rule.eq_log _ q15 q23)
                     have q25 := Tropic.Lin.radd Mist.kit q16 q14 (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.spot_intro Mist.kit q16 7 q14 29 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 29 5))
                       (Tropic.spot_intro Mist.kit q16 5 q12 29 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.spot_intro Mist.kit q16 8 q13 29 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q12)
                     have q26 := Tropic.Lin.rzNeg Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))) q25
                     have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzNeg _ _ _ q24)
                     have q28 := Tropic.spot_intro Mist.kit q16 10 (Tropic.Op.sub Mist.kit q5 (Real.log q15)) 29 rfl rfl
                     have q29 := Tropic.Lin.radd _ _ _ _ q28 _ _ q22 _ _ (Tropic.spot_intro Mist.kit q16 0 q5 29 rfl rfl) (Tropic.Op.subRow Mist.kit q5 (Real.log q15))
                     have q30 := Tropic.spot_intro Mist.kit q16 11 (Tropic.Op.sub Mist.kit q6 (Real.log q15)) 29 rfl rfl
                     have q31 := Tropic.Lin.radd _ _ _ _ q30 _ _ q22 _ _ (Tropic.spot_intro Mist.kit q16 1 q6 29 rfl rfl) (Tropic.Op.subRow Mist.kit q6 (Real.log q15))
                     have q32 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
                     have q33 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q32)
                     have q34 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                     have q35 := Tropic.Lin.ofGood Mist.kit q16 true q14 false (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 29 6)) q18 q34
                     have q40 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q11) true false
                     have q41 := Tropic.Step.prod_sign Mist.kit q3 q4 q8 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                     have q42 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q11) true true
                     let q44 := Geo.slack E (World.fin e)
                     have q61 := Tropic.Step.of_zero Mist.kit (Real.log q15) true Real.log_one
                     have q62 := Tropic.Lin.times Mist.kit q16 true q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q22 q61) 3
                     have q89 := fun (q1 : ¬q2 ≤ (q3 * q4)⁻¹) => have q39 := (fun (q37 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q11)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q11) q37) :); have q49 := (fun
                       (q36 : Tropic.Good Mist.kit false false q3) => have q43 := (Tropic.Step.prod_sign _ _ q4 q8 rfl _ false (Tropic.Step.of_zero Mist.kit q3 true q36) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :);
                       have q45 := (Mist.Rule.bridge_nn q44 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ q11) hs) (Iff.mpr q42 q43) :); have q46 := (Mist.Rule.bridge_nn q15 q44 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q15 _) (@And.left _ _
                       (@Geo.slack_basic E _))) q45 :); have q47 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q15) (Mist.Rule.eq_sign _ q15 true q23) q46 :); (Mist.Rule.bridge_pn q2 q11 false q39
                       (Iff.mpr q40 q41) q47 :) :); have q56 := (fun (q50 : Tropic.Good Mist.kit false false q4) => have q51 := (Tropic.Step.prod_sign _ q3 _ q8 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                       (Tropic.Step.of_zero Mist.kit q4 true q50) :); have q52 := (Mist.Rule.bridge_nn q44 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q44 q11) hs) (Iff.mpr q42 q51) :); have q53 := (Mist.Rule.bridge_nn q15 q44 true
                       (@Iff.mp _ _ (@Tropic.Op.leSub _ q15 q44) (@And.left _ _ (@Geo.slack_basic E _))) q52 :); have q54 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q15)
                       (Mist.Rule.eq_sign _ q15 true q23) q53 :); (Mist.Rule.bridge_pn q2 q11 false q39 (Iff.mpr q40 q41) q54 :) :); have q57 := (Tropic.Step.prod_nz Mist.kit q3 q4 q8 rfl q49 q56 :);
                       have q58 := (Tropic.Step.of_zero Mist.kit q10 false (Mist.Rule.log_mul _ _ _ rfl q57) :); have q59 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro Mist.kit q16 3 q10 29 rfl rfl) q58 :);
                       have q60 := (Tropic.Lin.plus Mist.kit q16 true q14 (Tropic.Pack.spot (Nat.pow 29 6)) q35 (Tropic.Pack.spot (Nat.pow 29 3)) q59 :); have q69 := (fun (q63 : Tropic.Good Mist.kit true true q3) =>
                       have q64 := (Tropic.Step.prod_sign _ _ q4 q8 rfl _ false q63 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q65 := (Mist.Rule.bridge_nn q44 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q44 q11) hs)
                       (Iff.mpr q42 q64) :); have q66 := (Mist.Rule.bridge_nn q15 q44 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q15 q44) (@And.left _ _ (@Geo.slack_basic E _))) q65 :); have q67 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
                       (Tropic.Good Mist.kit true true q15) (Mist.Rule.eq_sign _ q15 true q23) q66 :); (Mist.Rule.bridge_pn q2 q11 false q39 (Iff.mpr q40 q41) q67 :) :); have q70 := (Mist.Rule.bridge_lr q3 q15 false (@Iff.mp _ _
                       (@Tropic.Op.leSub _ q3 q15) (@Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin p e) _)) q69 :); have q77 := (fun (q71 : Tropic.Good Mist.kit true true q4) => have q72 := (Tropic.Step.prod_sign _ q3 _ q8 rfl false _
                       (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q71 :); have q73 := (Mist.Rule.bridge_nn q44 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q44 q11) hs) (Iff.mpr q42 q72) :); have q74 := (Mist.Rule.bridge_nn q15 q44 true
                       (@Iff.mp _ _ (@Tropic.Op.leSub _ q15 q44) (@And.left _ _ (@Geo.slack_basic E _))) q73 :); have q75 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q15)
                       (Mist.Rule.eq_sign _ q15 true q23) q74 :); (Mist.Rule.bridge_pn q2 q11 false q39 (Iff.mpr q40 q41) q75 :) :); have q78 := (Mist.Rule.bridge_lr q4 q15 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q4 q15)
                       (@Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin p e) _)) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Lin.ofGood _ _ true q14 true _ _ q28 q70)
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Lin.ofGood _ _ true q14 true _ _ q30 q78) :); have q80 := (Tropic.Lin.plus Mist.kit q16 true q14 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 29 9))) 3) q62 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _
                       (Tropic.Lin.plus _ _ _ _ _ q33 _ q60) _ q80 :); have q87 := (fun (q82 : Tropic.Good Mist.kit true true q11) => have q83 := (Mist.Rule.bridge_nn q44 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q44 q11) hs) q82 :);
                       have q84 := (Mist.Rule.bridge_nn q15 q44 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q15 q44) (@And.left _ _ (@Geo.slack_basic E _))) q83 :); have q85 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
                       (Tropic.Good Mist.kit true true q15) (Mist.Rule.eq_sign _ q15 true q23) q84 :); (Mist.Rule.bridge_pn q2 q11 false q39 (Iff.mpr q40 q41) q85 :) :);
                       (Tropic.Lin.finish Mist.kit q16 true q14 true (Tropic.Pack.spot (Nat.pow 29 7)) (@Tropic.spot_intro _ _ 7 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot
                          (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot
                          (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))))
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 3))))
                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) 3) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 29 11)))))) q81 0 (@Tropic.checked _ q16 _ 29 rfl rfl) (Mist.Rule.bridge_s q2 q11 false q39 q87) :)
                     exact byContradiction q89), ?_, ?_, ?_⟩, ?_⟩
  · have hx : (World.fin e).v u.D ≤ (World.fin e).v d := by
      obtain ⟨x,hx⟩ := hd
      rw [hx]; push_cast
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := World.v (World.fin e)
       let q3 := DFunLike.coe q2 (Nat.cast d * Nat.cast x)
       let q4 := DFunLike.coe q2 (Nat.cast d)
       let q5 := Real.log q3
       let q6 := Real.log q4
       let q7 := Tropic.Op.sub Mist.kit q5 q6
       let q8 := DFunLike.coe q2 (Nat.cast x)
       let q9 := Real.log q8
       let q10 := Tropic.Op.mul Mist.kit q4 q8
       let q11 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 q9) (Real.log q10)
       let q12 := Tropic.Step.one Mist.kit
       let q13 : (Tropic.Basis Mist.kit) := { base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => q6) (Tropic.fork Mist.kit 2 (fun h => q5) fun h => q9)) (Tropic.fork Mist.kit 5
         (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit q6 q9) fun h => q11) (Tropic.fork Mist.kit 6 (fun h => Real.log q10) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit q9 (Real.log q12)) fun h => Real.log q12))) }
       have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 2 q5 19 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q6)
       have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 3 q9 19 rfl rfl) _ _ (@Tropic.spot_intro _ q13 4 _ 19 rfl rfl) rfl
       have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
       have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q13 q5 _ (Tropic.spot_intro Mist.kit q13 2 q5 19 rfl rfl) _ _ (@Tropic.spot_intro _ q13 6 _ 19 rfl rfl) (@Mist.Rule.eq_log q3 q10 (@Mist.Abs.mul _ _ q2 _ _)))
       have q18 := Tropic.spot_intro Mist.kit q13 8 (Real.log q12) 19 rfl rfl
       have q19 := Tropic.spot_intro Mist.kit q13 7 (Tropic.Op.sub Mist.kit q9 (Real.log q12)) 19 rfl rfl
       have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ q18 _ _ (Tropic.spot_intro Mist.kit q13 3 q9 19 rfl rfl) (Tropic.Op.subRow Mist.kit q9 (Real.log q12))
       have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 q11 _ (@Tropic.spot_intro _ q13 5 q11 19 rfl rfl) _ _ (@Tropic.spot_intro _ q13 6 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ q13 4 _ 19 rfl rfl)
         (@Tropic.Op.subRow _ _ _))) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20)
       have q22 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q21)
       let q25 := Tropic.Op.sub Mist.kit q3 q4
       have q28 := @Mist.Abs.mul ℂ Complex.instField q2 (Nat.cast d) (Nat.cast x)
       have q42 := Tropic.Step.of_zero Mist.kit (Real.log q12) true Real.log_one
       have q48 := @Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin p e) x
       have q49 := @Iff.mp (DFunLike.coe q2 (Nat.cast x) ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q12)) (Tropic.Op.leSub Mist.kit q8 q12) q48
       have q58 := fun (q1 : ¬q3 ≤ q4) => have q27 := (fun (q24 : Tropic.Good Mist.kit true true q25) => have q26 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q25) (Tropic.Op.leSub Mist.kit q3 q4) q24 :); (q1 q26 :) :); have q32 := (fun
         (q23 : Tropic.Good Mist.kit false false q4) => have q29 := (Tropic.Step.prod_sign _ _ q8 q10 rfl _ false (Tropic.Step.of_zero Mist.kit q4 true q23) (@And.left _ _ (@Mist.Abs.basic _ _ q2 _)) :); have q30 := (@Iff.mpr
         (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q28) q29 :); (Mist.Rule.bridge_pn q3 q4 false q27 (@And.left _ _ (@Mist.Abs.basic _ _ q2 _)) q30 :) :); have q37 := (fun
         (q33 : Tropic.Good Mist.kit false false q8) => have q34 := (Tropic.Step.prod_sign _ q4 _ q10 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ q2 _)) (Tropic.Step.of_zero Mist.kit q8 true q33) :); have q35 := (@Iff.mpr
         (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q28) q34 :); (Mist.Rule.bridge_pn q3 q4 false q27 (@And.left _ _ (@Mist.Abs.basic _ _ q2 _)) q35 :) :);
         have q38 := (Tropic.Step.prod_nz Mist.kit q4 q8 q10 rfl q32 q37 :); have q39 := (Tropic.Step.of_zero Mist.kit q11 false (Mist.Rule.log_mul _ _ _ rfl q38) :); have q40 := (Tropic.Lin.ofGood Mist.kit q13 true q7 false q11
         (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro Mist.kit q13 5 q11 19 rfl rfl) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.spot (Nat.pow 19 5)) q40 :); have q47 := (fun
         (q43 : Tropic.Good Mist.kit true true q8) => have q44 := (Tropic.Step.prod_sign _ q4 _ q10 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ q2 _)) q43 :); have q45 := (@Iff.mpr (Tropic.Good Mist.kit true true q3)
         (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q28) q44 :); (Mist.Rule.bridge_pn q3 q4 false q27 (@And.left _ _ (@Mist.Abs.basic _ _ q2 _)) q45 :) :); have q50 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q19
         (Mist.Rule.bridge_lr q8 q12 false q49 q47) :); have q51 := (Tropic.Lin.plus Mist.kit q13 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q18 q42) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 7))) q50 :); have q56 := (fun (q52 : Tropic.Good Mist.kit true true q4) => have q53 := (Tropic.Step.prod_sign _ _ q8 q10 rfl _ false q52 (@And.left _ _ (@Mist.Abs.basic _ _ q2 _)) :); have q54 := (@Iff.mpr
         (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q28) q53 :); (Mist.Rule.bridge_pn q3 q4 false q27 (@And.left _ _ (@Mist.Abs.basic _ _ q2 _)) q54 :) :);
         (Tropic.Lin.finish Mist.kit q13 true q7 true (Tropic.Pack.spot (Nat.pow 19 0)) (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
            (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot
            (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))
            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q51) 0 (@Tropic.checked _ q13 _ 19 rfl rfl) (Mist.Rule.bridge_s q3 q4 false q27 q56) :)
       exact byContradiction q58)
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v (World.fin e)) (Nat.cast d)
     let q3 := DFunLike.coe (World.v (World.fin e)) (Nat.cast c.a)
     let q4 := DFunLike.coe (World.v (World.fin e)) (Nat.cast (Param.D u))
     let q5 : ℝ := Tropic.Op.mul Mist.kit q3 q4
     let q6 : ℝ := Tropic.Op.inv Mist.kit q5
     let q7 : ℝ := Tropic.Op.mul Mist.kit q2 q6
     let q8 := Real.log q7
     let q9 : ℝ := Tropic.Step.one Mist.kit
     let q10 : ℝ := Tropic.Op.sub Mist.kit (Real.log q9) q8
     have q11 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => q10) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)))) }) 0
       (Real.log q3) 33 rfl rfl
     have q12 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => q10) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)))) }) 1
       (Real.log q4) 33 rfl rfl
     have q13 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => q10) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)))) }) 2
       (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) 33 rfl rfl
     have q14 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4))
     have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 33 rfl rfl) _ _ q13 (@Tropic.Op.subRow _ _ _))
     have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q14) _ q15
     have q17 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => q10) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)))) }) 5
       (Real.log q6) 33 rfl rfl
     have q18 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => q10) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)))) }) 4
       (Real.log q5) 33 rfl rfl
     have q19 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => q10) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)))) }) 6
       (Tropic.Step.zero Mist.kit) 33 rfl rfl
     have q20 := Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 (Mist.Rule.log_inv q5)
     have q21 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 7 _ 33 rfl rfl) _ _ q17 _ _ (@Tropic.spot_intro _ _ 8 _ 33 rfl rfl) rfl)
     have q22 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
     have q23 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => q10) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)))) }) 9
       (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) 33 rfl rfl
     have q24 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => q10) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)))) }) 10 q8 33 rfl rfl
     have q25 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => q10) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)))) }) 8
       (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) 33 rfl rfl
     have q26 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8
     have q27 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 11 q10 33 rfl rfl) _ _ q24 _ _ (@Tropic.spot_intro _ _ 12 _ 33 rfl rfl) (Tropic.Op.subRow Mist.kit (Real.log q9) q8)
     have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ q25 q26) _ (Tropic.Lin.rzNeg _ _ _ q27)
     have q29 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => q10) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)))) }) 13
       (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) 33 rfl rfl
     have q30 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => q10) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)))) }) 7
       (Real.log q2) 33 rfl rfl
     have q31 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q2)
     have q32 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => q10) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)))) }) 14
       (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)) 33 rfl rfl
     have q33 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => q10) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)))) }) 12
       (Real.log q9) 33 rfl rfl
     have q34 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q9)
     have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q12 q31) _ (Tropic.Lin.radd _ _ _ _ q32 _ _ q33 _ _ q11 q34)
     have q36 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q35)
     have q41 := Tropic.Step.inv_good Mist.kit q5 q6 (@Eq.refl ℝ q6) true false
     have q42 := Tropic.Step.prod_sign Mist.kit q3 q4 q5 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q43 := Tropic.Step.prod_sign _ q2 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Iff.mpr q41 q42)
     let q44 : ℝ := Tropic.Op.inv Mist.kit (@Nat.cast Real Real.instNatCast (@a E u c))
     have q45 := @Eq.refl ℝ q44
     have q46 := Tropic.Step.inv_good ((Mist.kit : Tropic.Kit) :) (((Nat.cast c.a) : ℝ) :) ((q44 : Mist.kit.K) :) q45 ((true : Bool) :) ((true : Bool) :)
     have q47 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q44 q3)) (Tropic.Op.leSub Mist.kit q44 q3) (@And.left _ _ (@And.right _ _ ha))
     have q49 := Tropic.Op.leSub ((Mist.kit : Tropic.Kit) :) ((q9 : Mist.kit.K) :) (((Nat.cast c.a) : ℝ) :)
     have q50 := @Iff.mp (@LE.le ℝ _ 1 (Nat.cast c.a)) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 (@Nat.cast Real Real.instNatCast (@a E u c)))) q49 (@And.left _ _ ha)
     let q54 : ℝ := Tropic.Op.inv Mist.kit (@Nat.cast Real Real.instNatCast (Param.D u))
     have q55 := @Eq.refl ℝ q54
     have q56 := Tropic.Step.inv_good ((Mist.kit : Tropic.Kit) :) (((Nat.cast (Param.D u)) : ℝ) :) ((q54 : Mist.kit.K) :) q55 ((true : Bool) :) ((true : Bool) :)
     have q57 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q54 q4)) (Tropic.Op.leSub Mist.kit q54 q4) (@And.left _ _ (@And.right _ _ hD))
     have q59 := Tropic.Op.leSub ((Mist.kit : Tropic.Kit) :) ((q9 : Mist.kit.K) :) (((Nat.cast (Param.D u)) : ℝ) :)
     have q60 := @Iff.mp (@LE.le ℝ _ 1 (Nat.cast (Param.D u))) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 (@Nat.cast Real Real.instNatCast (Param.D u)))) q59 (@And.left _ _ hD)
     have q65 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h =>
                                                 Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => q10) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)))) }) 3
       (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) 33 rfl rfl
     have q66 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q70 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q2)) (Tropic.Op.leSub Mist.kit q4 q2) hx
     have q76 := Tropic.Step.inv_good Mist.kit q5 q6 (@Eq.refl ℝ q6) false false
     have q81 := Tropic.Step.of_zero Mist.kit (Real.log q9) true Real.log_one
     have q82 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q33 q81) 2
     have q93 := @Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin p e) c.a
     have q94 := @Iff.mp (DFunLike.coe (World.v (World.fin e)) (Nat.cast c.a) ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q9)) (Tropic.Op.leSub Mist.kit q3 q9) q93
     have q102 := fun (q1 : ¬1 ≤ q2 * (q3 * q4)⁻¹) => have q40 := (fun (q38 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q7)) => have q39 := (@Iff.mpr (1 ≤ q2 * (q3 * q4)⁻¹) (Tropic.Good Mist.kit true true
       (Tropic.Op.sub Mist.kit q9 q7)) (Tropic.Op.leSub Mist.kit q9 q7) q38 :); (q1 q39 :) :); have q52 := (fun (q37 : Tropic.Good Mist.kit false false q3) => have q48 := (Mist.Rule.bridge_nn q44 q3 true q47
       (Tropic.Step.of_zero Mist.kit q3 true q37) :); have q51 := (Mist.Rule.bridge_nn q9 (Nat.cast c.a) true q50 (Iff.mp q46 q48) :); (Mist.Rule.bridge_pn q9 q7 false q40 q43 q51 :) :); have q62 := (fun
       (q53 : Tropic.Good Mist.kit false false q4) => have q58 := (Mist.Rule.bridge_nn q54 q4 true q57 (Tropic.Step.of_zero Mist.kit q4 true q53) :); have q61 := (Mist.Rule.bridge_nn q9 (Nat.cast (Param.D u)) true q60 (Iff.mp q56 q58) :);
       (Mist.Rule.bridge_pn q9 q7 false q40 q43 q61 :) :); have q63 := (Tropic.Step.prod_nz Mist.kit q3 q4 q5 rfl q52 q62 :); have q64 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
       (Real.log q4)) (Real.log q5)) false (Mist.Rule.log_mul _ _ _ rfl q63) :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q19 q66) (Tropic.Pack.spot (Nat.pow 33 3))
       (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q65 q64) :); have q68 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q36) _ q67 :); have q74 := (fun (q69 : Tropic.Good Mist.kit false false q2) =>
       have q71 := (Mist.Rule.bridge_nn q4 q2 true q70 (Tropic.Step.of_zero Mist.kit q2 true q69) :); have q72 := (Iff.mp q56 (Mist.Rule.bridge_nn q54 q4 true q57 q71) :); have q73 := (Mist.Rule.bridge_nn q9 (Nat.cast
       (Param.D u)) true q60 q72 :); (Mist.Rule.bridge_pn q9 q7 false q40 q43 q73 :) :); have q78 := (fun (q75 : Tropic.Good Mist.kit false false q6) => Tropic.Step.prod_nz Mist.kit q3 q4 q5 (@Eq.refl ℝ q5) q52 q62 (Iff.mp q76 q75) :);
       have q79 := (Tropic.Step.prod_nz Mist.kit q2 q6 q7 rfl q74 q78 :); have q80 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) true (Mist.Rule.log_mul _ _ _ rfl q79) :);
       have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q23 q80) _ q82 :); have q87 := (fun (q84 : Tropic.Good Mist.kit true true q4) => have q85 := (Iff.mp q56
       (Mist.Rule.bridge_nn q54 q4 true q57 q84) :); have q86 := (Mist.Rule.bridge_nn q9 (Nat.cast (Param.D u)) true q60 q85 :); (Mist.Rule.bridge_pn q9 q7 false q40 q43 q86 :) :); have q88 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q29
       (Mist.Rule.bridge_lr q4 q2 false q70 q87) :); have q92 := (fun (q89 : Tropic.Good Mist.kit true true q3) => have q90 := (Iff.mp q46 (Mist.Rule.bridge_nn q44 q3 true q47 q89) :); have q91 := (Mist.Rule.bridge_nn q9
       (Nat.cast c.a) true q50 q90 :); (Mist.Rule.bridge_pn q9 q7 false q40 q43 q91 :) :); have q95 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q32 (Mist.Rule.bridge_lr q3 q9 false q94 q92) :); have q96 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))) q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ q68 _ (Tropic.Lin.plus _ _ _ _ _ q83 _ q96) :); have q100 := (fun
       (q98 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz Mist.kit q2 q6 q7 rfl q74 q78 (Tropic.Step.sign_zero _ _ q43 q98) :);
       (Tropic.Lin.finish Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                        (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q5)) fun h => Real.log q5)
                                        (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q2) fun h =>
          Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) q8) fun h => q8)) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11
          (fun h => q10) fun h => Real.log q9) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)))) }) true q10 true (Tropic.Pack.spot
          (Nat.pow 33 11)) (@Tropic.spot_intro _ _ 11 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
          (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 33 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13))
          (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 33 0))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))
          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))))) q97 0
          (@Tropic.checked _ _ _ 33 rfl rfl) (Mist.Rule.bridge_s q9 q7 false q40 q100) :)
     exact byContradiction q102)
  · rw [fin15 e (alpha15 A hd hj)]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v (World.fin e)) (Nat.cast c.a)
     let q3 := DFunLike.coe (World.v (World.fin e)) (Nat.cast (Param.D u))
     let q4 := Real.log q2
     let q5 := Real.log q3
     let q6 := Tropic.Op.add Mist.kit q4 q5
     let q7 := Tropic.Op.mul Mist.kit q2 q3
     let q8 := Real.log q7
     let q9 := Tropic.Op.sub Mist.kit q6 q8
     let q10 := Tropic.Op.inv Mist.kit q7
     let q11 := Real.log q10
     let q12 := Tropic.Step.one Mist.kit
     let q13 := Tropic.Op.add Mist.kit (Real.log q12) q11
     let q14 := Tropic.Op.mul Mist.kit q12 q10
     let q15 := Real.log q14
     let q16 := Tropic.Op.sub Mist.kit q13 q15
     let q17 := Tropic.Op.sub Mist.kit (Real.log q12) q15
     let q18 : (Tropic.Basis Mist.kit) := { base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => q5) fun h => q6)) (Tropic.fork Mist.kit 4
                                              (Tropic.fork Mist.kit 3 (fun h => q9) fun h => q8) (Tropic.fork Mist.kit 5 (fun h => q11) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h =>
       Real.log q12) (Tropic.fork Mist.kit 8 (fun h => q13) fun h => q16)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q15) fun h => q17) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit q4 (Real.log q12)) fun h =>
       Tropic.Op.sub Mist.kit q5 (Real.log q12)))) }
     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 0 q4 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 1 q5 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 2 q6 33 rfl rfl) (@Eq.refl ℝ q6)
     have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 3 q9 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 4 q8 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 2 q6 33 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
     have q21 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzNeg _ _ _ q20)
     have q22 := Tropic.spot_intro Mist.kit q18 6 (Tropic.Step.zero Mist.kit) 33 rfl rfl
     have q23 := Tropic.Lin.radd Mist.kit q18 q11 (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro Mist.kit q18 5 q11 33 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro Mist.kit q18 4 q8 33 rfl rfl)
       (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 33 6)) q22 (Mist.Rule.log_inv q7)
     have q24 := Tropic.spot_intro Mist.kit q18 7 (Real.log q12) 33 rfl rfl
     have q25 := Tropic.Lin.radd _ _ _ _ q24 _ _ (Tropic.spot_intro Mist.kit q18 5 q11 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 8 q13 33 rfl rfl) rfl
     have q26 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzNeg _ _ _ q25)
     have q27 := Tropic.Lin.radd Mist.kit q18 q16 (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.spot_intro Mist.kit q18 9 q16 33 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.spot_intro Mist.kit q18 10 q15 33 rfl rfl) q13
       (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.spot_intro Mist.kit q18 8 q13 33 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q15)
     have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 11 q17 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 10 q15 33 rfl rfl) _ _ q24 (Tropic.Op.subRow Mist.kit (Real.log q12) q15)
     have q29 := Tropic.Lin.rzNeg Mist.kit q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) q28
     have q30 := Tropic.spot_intro Mist.kit q18 12 (Tropic.Op.sub Mist.kit q4 (Real.log q12)) 33 rfl rfl
     have q31 := Tropic.Lin.radd _ _ _ _ q30 _ _ q24 _ _ (Tropic.spot_intro Mist.kit q18 0 q4 33 rfl rfl) (Tropic.Op.subRow Mist.kit q4 (Real.log q12))
     have q32 := Tropic.spot_intro Mist.kit q18 13 (Tropic.Op.sub Mist.kit q5 (Real.log q12)) 33 rfl rfl
     have q33 := Tropic.Lin.radd _ _ _ _ q32 _ _ q24 _ _ (Tropic.spot_intro Mist.kit q18 1 q5 33 rfl rfl) (Tropic.Op.subRow Mist.kit q5 (Real.log q12))
     have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29) _ (Tropic.Lin.rzPlus _ _ _ q31 _ q33)
     have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q26) _ q34
     have q36 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q43 := fun (q41 : ¬Tropic.Good Mist.kit true false q12) => Mist.Rule.bridge_np q3 q12 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q12) (@Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin p e) _)) q41 (@And.left _ _
       (@Mist.Abs.basic _ _ _ _))
     have q44 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q10) true false
     have q45 := Tropic.Step.prod_sign Mist.kit q2 q3 q7 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q46 := Tropic.Step.prod_sign _ _ _ _ rfl _ _ (byContradiction q43) (Iff.mpr q44 q45)
     have q47 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q10) true true
     let q49 := Geo.slack E (World.fin e)
     have q63 := Tropic.Step.of_zero Mist.kit (Real.log q12) true Real.log_one
     have q64 := Tropic.Lin.times Mist.kit q18 true q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q24 q63) 2
     have q69 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q10) false false
     have q93 := fun (q1 : ¬1 ≤ 1 * (q2 * q3)⁻¹) => have q40 := (fun (q38 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q14)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q12 q14) q38) :); have q52 := (fun
       (q37 : Tropic.Good Mist.kit false false q2) => have q48 := (Tropic.Step.prod_sign _ _ q3 q7 rfl _ false (Tropic.Step.of_zero Mist.kit q2 true q37) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :);
       have q50 := (Mist.Rule.bridge_nn q49 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ q10) hs) (Iff.mpr q47 q48) :); have q51 := (Mist.Rule.bridge_nn q12 q49 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q12 _) (@And.left _ _
       (@Geo.slack_basic E _))) q50 :); (Mist.Rule.bridge_pn q12 q14 false q40 q46 q51 :) :); have q57 := (fun (q53 : Tropic.Good Mist.kit false false q3) => have q54 := (Tropic.Step.prod_sign _ q2 _ q7 rfl false _ (@And.left _ _
       (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q3 true q53) :); have q55 := (Mist.Rule.bridge_nn q49 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q49 q10) hs) (Iff.mpr q47 q54) :); have q56 := (Mist.Rule.bridge_nn q12 q49 true
       (@Iff.mp _ _ (@Tropic.Op.leSub _ q12 q49) (@And.left _ _ (@Geo.slack_basic E _))) q55 :); (Mist.Rule.bridge_pn q12 q14 false q40 q46 q56 :) :); have q58 := (Tropic.Step.prod_nz Mist.kit q2 q3 q7 rfl q52 q57 :);
       have q59 := (Tropic.Step.of_zero Mist.kit q9 false (Mist.Rule.log_mul _ _ _ rfl q58) :); have q60 := (Tropic.Lin.ofGood Mist.kit q18 true q17 false q9 (Tropic.Pack.spot (Nat.pow 33 3))
       (Tropic.spot_intro Mist.kit q18 3 q9 33 rfl rfl) q59 :); have q61 := (Tropic.Lin.plus Mist.kit q18 true q17 (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q22 q36) (Tropic.Pack.spot (Nat.pow 33 3)) q60 :);
       have q62 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q35) _ q61 :); have q67 := (fun (q65 : Tropic.Good Mist.kit false false q12) => Mist.Rule.bridge_pn q12 q14 false q40 q46 (Tropic.Step.of_zero _ _ true q65) :);
       have q71 := (fun (q68 : Tropic.Good Mist.kit false false q10) => Tropic.Step.prod_nz Mist.kit q2 q3 q7 (@Eq.refl ℝ q7) q52 q57 (Iff.mp q69 q68) :); have q72 := (Mist.Rule.log_mul _ _ _ rfl
       (Tropic.Step.prod_nz _ _ _ _ rfl q67 q71) :); have q73 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro Mist.kit q18 9 q16 33 rfl rfl) (Tropic.Step.of_zero Mist.kit q16 true q72) :);
       have q74 := (Tropic.Lin.plus Mist.kit q18 true q17 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) 2) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q73 :); have q79 := (fun
       (q75 : Tropic.Good Mist.kit true true q2) => have q76 := (Tropic.Step.prod_sign _ _ q3 q7 rfl _ false q75 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q77 := (Mist.Rule.bridge_nn q49 q10 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q49 q10) hs) (Iff.mpr q47 q76) :); have q78 := (Mist.Rule.bridge_nn q12 q49 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q12 q49) (@And.left _ _ (@Geo.slack_basic E _))) q77 :);
       (Mist.Rule.bridge_pn q12 q14 false q40 q46 q78 :) :); have q80 := (Mist.Rule.bridge_lr q2 q12 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q12) (@Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin p e) _)) q79 :); have q85 := (fun
       (q81 : Tropic.Good Mist.kit true true q3) => have q82 := (Tropic.Step.prod_sign _ q2 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q81 :); have q83 := (Mist.Rule.bridge_nn q49 q10 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q49 q10) hs) (Iff.mpr q47 q82) :); have q84 := (Mist.Rule.bridge_nn q12 q49 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q12 q49) (@And.left _ _ (@Geo.slack_basic E _))) q83 :);
       (Mist.Rule.bridge_pn q12 q14 false q40 q46 q84 :) :); have q86 := (Mist.Rule.bridge_lr q3 q12 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q12) (@Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin p e) _)) q85 :);
       have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Lin.ofGood _ _ true q17 true _ _ q30 q80) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))
       (Tropic.Lin.ofGood _ _ true q17 true _ _ q32 q86) :); have q88 := (Tropic.Lin.plus _ _ _ _ _ q62 _ (Tropic.Lin.plus _ _ _ _ _ q74 _ q87) :); have q91 := (fun (q89 : Tropic.Good Mist.kit true true q14) =>
       Tropic.Step.prod_nz _ _ _ _ rfl q67 q71 (Tropic.Step.sign_zero _ _ q46 q89) :); (Tropic.Lin.finish Mist.kit q18 true q17 true (Tropic.Pack.spot (Nat.pow 33 11)) (@Tropic.spot_intro _ _ 11 _ 33 rfl rfl) (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
                                                                                          (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                          (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))) (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 33 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 5)))
                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                          (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))))
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap
                                                                                          (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Pack.spot (Nat.pow 33 7)))
                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 3))))
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 33 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 33 13)))))) q88 0 (@Tropic.checked _ q18 _ 33 rfl rfl) (Mist.Rule.bridge_s q12 q14 false q40 q91) :)
     exact byContradiction q93)
  · rw [fin15 e (site15 A hd hj hp)]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v (World.fin e)) (Nat.cast c.a)
     let q3 := DFunLike.coe (World.v (World.fin e)) (Nat.cast (Param.D u))
     let q4 := Real.log q2
     let q5 := Real.log q3
     let q6 := Tropic.Op.add Mist.kit q4 q5
     let q7 := Tropic.Op.mul Mist.kit q2 q3
     let q8 := Real.log q7
     let q9 := Tropic.Op.sub Mist.kit q6 q8
     let q10 := Tropic.Op.inv Mist.kit q7
     let q11 := Real.log q10
     let q12 := Tropic.Step.one Mist.kit
     let q13 := Tropic.Op.add Mist.kit (Real.log q12) q11
     let q14 := Tropic.Op.mul Mist.kit q12 q10
     let q15 := Real.log q14
     let q16 := Tropic.Op.sub Mist.kit q13 q15
     let q17 := Tropic.Op.sub Mist.kit (Real.log q12) q15
     let q18 : (Tropic.Basis Mist.kit) := { base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => q5) fun h => q6)) (Tropic.fork Mist.kit 4
                                              (Tropic.fork Mist.kit 3 (fun h => q9) fun h => q8) (Tropic.fork Mist.kit 5 (fun h => q11) fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h =>
       Real.log q12) (Tropic.fork Mist.kit 8 (fun h => q13) fun h => q16)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q15) fun h => q17) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit q4 (Real.log q12)) fun h =>
       Tropic.Op.sub Mist.kit q5 (Real.log q12)))) }
     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 0 q4 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 1 q5 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 2 q6 33 rfl rfl) (@Eq.refl ℝ q6)
     have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 3 q9 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 4 q8 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 2 q6 33 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
     have q21 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzNeg _ _ _ q20)
     have q22 := Tropic.spot_intro Mist.kit q18 6 (Tropic.Step.zero Mist.kit) 33 rfl rfl
     have q23 := Tropic.Lin.radd Mist.kit q18 q11 (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro Mist.kit q18 5 q11 33 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro Mist.kit q18 4 q8 33 rfl rfl)
       (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 33 6)) q22 (Mist.Rule.log_inv q7)
     have q24 := Tropic.spot_intro Mist.kit q18 7 (Real.log q12) 33 rfl rfl
     have q25 := Tropic.Lin.radd _ _ _ _ q24 _ _ (Tropic.spot_intro Mist.kit q18 5 q11 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 8 q13 33 rfl rfl) rfl
     have q26 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzNeg _ _ _ q25)
     have q27 := Tropic.Lin.radd Mist.kit q18 q16 (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.spot_intro Mist.kit q18 9 q16 33 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.spot_intro Mist.kit q18 10 q15 33 rfl rfl) q13
       (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.spot_intro Mist.kit q18 8 q13 33 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q15)
     have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 11 q17 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 10 q15 33 rfl rfl) _ _ q24 (Tropic.Op.subRow Mist.kit (Real.log q12) q15)
     have q29 := Tropic.Lin.rzNeg Mist.kit q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) q28
     have q30 := Tropic.spot_intro Mist.kit q18 12 (Tropic.Op.sub Mist.kit q4 (Real.log q12)) 33 rfl rfl
     have q31 := Tropic.Lin.radd _ _ _ _ q30 _ _ q24 _ _ (Tropic.spot_intro Mist.kit q18 0 q4 33 rfl rfl) (Tropic.Op.subRow Mist.kit q4 (Real.log q12))
     have q32 := Tropic.spot_intro Mist.kit q18 13 (Tropic.Op.sub Mist.kit q5 (Real.log q12)) 33 rfl rfl
     have q33 := Tropic.Lin.radd _ _ _ _ q32 _ _ q24 _ _ (Tropic.spot_intro Mist.kit q18 1 q5 33 rfl rfl) (Tropic.Op.subRow Mist.kit q5 (Real.log q12))
     have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29) _ (Tropic.Lin.rzPlus _ _ _ q31 _ q33)
     have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q26) _ q34
     have q36 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q43 := fun (q41 : ¬Tropic.Good Mist.kit true false q12) => Mist.Rule.bridge_np q3 q12 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q12) (@Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin p e) _)) q41 (@And.left _ _
       (@Mist.Abs.basic _ _ _ _))
     have q44 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q10) true false
     have q45 := Tropic.Step.prod_sign Mist.kit q2 q3 q7 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q46 := Tropic.Step.prod_sign _ _ _ _ rfl _ _ (byContradiction q43) (Iff.mpr q44 q45)
     have q47 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q10) true true
     let q49 := Geo.slack E (World.fin e)
     have q63 := Tropic.Step.of_zero Mist.kit (Real.log q12) true Real.log_one
     have q64 := Tropic.Lin.times Mist.kit q18 true q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q24 q63) 2
     have q69 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q10) false false
     have q93 := fun (q1 : ¬1 ≤ 1 * (q2 * q3)⁻¹) => have q40 := (fun (q38 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q14)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q12 q14) q38) :); have q52 := (fun
       (q37 : Tropic.Good Mist.kit false false q2) => have q48 := (Tropic.Step.prod_sign _ _ q3 q7 rfl _ false (Tropic.Step.of_zero Mist.kit q2 true q37) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :);
       have q50 := (Mist.Rule.bridge_nn q49 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ q10) hs) (Iff.mpr q47 q48) :); have q51 := (Mist.Rule.bridge_nn q12 q49 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q12 _) (@And.left _ _
       (@Geo.slack_basic E _))) q50 :); (Mist.Rule.bridge_pn q12 q14 false q40 q46 q51 :) :); have q57 := (fun (q53 : Tropic.Good Mist.kit false false q3) => have q54 := (Tropic.Step.prod_sign _ q2 _ q7 rfl false _ (@And.left _ _
       (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q3 true q53) :); have q55 := (Mist.Rule.bridge_nn q49 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q49 q10) hs) (Iff.mpr q47 q54) :); have q56 := (Mist.Rule.bridge_nn q12 q49 true
       (@Iff.mp _ _ (@Tropic.Op.leSub _ q12 q49) (@And.left _ _ (@Geo.slack_basic E _))) q55 :); (Mist.Rule.bridge_pn q12 q14 false q40 q46 q56 :) :); have q58 := (Tropic.Step.prod_nz Mist.kit q2 q3 q7 rfl q52 q57 :);
       have q59 := (Tropic.Step.of_zero Mist.kit q9 false (Mist.Rule.log_mul _ _ _ rfl q58) :); have q60 := (Tropic.Lin.ofGood Mist.kit q18 true q17 false q9 (Tropic.Pack.spot (Nat.pow 33 3))
       (Tropic.spot_intro Mist.kit q18 3 q9 33 rfl rfl) q59 :); have q61 := (Tropic.Lin.plus Mist.kit q18 true q17 (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q22 q36) (Tropic.Pack.spot (Nat.pow 33 3)) q60 :);
       have q62 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q35) _ q61 :); have q67 := (fun (q65 : Tropic.Good Mist.kit false false q12) => Mist.Rule.bridge_pn q12 q14 false q40 q46 (Tropic.Step.of_zero _ _ true q65) :);
       have q71 := (fun (q68 : Tropic.Good Mist.kit false false q10) => Tropic.Step.prod_nz Mist.kit q2 q3 q7 (@Eq.refl ℝ q7) q52 q57 (Iff.mp q69 q68) :); have q72 := (Mist.Rule.log_mul _ _ _ rfl
       (Tropic.Step.prod_nz _ _ _ _ rfl q67 q71) :); have q73 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro Mist.kit q18 9 q16 33 rfl rfl) (Tropic.Step.of_zero Mist.kit q16 true q72) :);
       have q74 := (Tropic.Lin.plus Mist.kit q18 true q17 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) 2) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q73 :); have q79 := (fun
       (q75 : Tropic.Good Mist.kit true true q2) => have q76 := (Tropic.Step.prod_sign _ _ q3 q7 rfl _ false q75 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q77 := (Mist.Rule.bridge_nn q49 q10 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q49 q10) hs) (Iff.mpr q47 q76) :); have q78 := (Mist.Rule.bridge_nn q12 q49 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q12 q49) (@And.left _ _ (@Geo.slack_basic E _))) q77 :);
       (Mist.Rule.bridge_pn q12 q14 false q40 q46 q78 :) :); have q80 := (Mist.Rule.bridge_lr q2 q12 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q12) (@Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin p e) _)) q79 :); have q85 := (fun
       (q81 : Tropic.Good Mist.kit true true q3) => have q82 := (Tropic.Step.prod_sign _ q2 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q81 :); have q83 := (Mist.Rule.bridge_nn q49 q10 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q49 q10) hs) (Iff.mpr q47 q82) :); have q84 := (Mist.Rule.bridge_nn q12 q49 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q12 q49) (@And.left _ _ (@Geo.slack_basic E _))) q83 :);
       (Mist.Rule.bridge_pn q12 q14 false q40 q46 q84 :) :); have q86 := (Mist.Rule.bridge_lr q3 q12 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q12) (@Mist.Ultra.nat _ _ _ (@World.instUltraComplexVFin p e) _)) q85 :);
       have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Lin.ofGood _ _ true q17 true _ _ q30 q80) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))
       (Tropic.Lin.ofGood _ _ true q17 true _ _ q32 q86) :); have q88 := (Tropic.Lin.plus _ _ _ _ _ q62 _ (Tropic.Lin.plus _ _ _ _ _ q74 _ q87) :); have q91 := (fun (q89 : Tropic.Good Mist.kit true true q14) =>
       Tropic.Step.prod_nz _ _ _ _ rfl q67 q71 (Tropic.Step.sign_zero _ _ q46 q89) :); (Tropic.Lin.finish Mist.kit q18 true q17 true (Tropic.Pack.spot (Nat.pow 33 11)) (@Tropic.spot_intro _ _ 11 _ 33 rfl rfl) (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
                                                                                          (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                          (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))) (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 33 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 5)))
                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                          (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))))
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap
                                                                                          (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Pack.spot (Nat.pow 33 7)))
                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 3))))
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 33 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 33 13)))))) q88 0 (@Tropic.checked _ q18 _ 33 rfl rfl) (Mist.Rule.bridge_s q12 q14 false q40 q91) :)
     exact byContradiction q93)
  · rw [c.m_def, Nat.cast_pow, Nat.cast_mul, map_pow, map_mul, ← mul_pow]
    exact pow_le_one₀ (by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Eq.refl ℝ (Tropic.Op.inv Mist.kit (Tropic.Op.mul Mist.kit (DFunLike.coe (World.v (World.fin e)) (Nat.cast c.a)) (DFunLike.coe (World.v (World.fin e)) (Nat.cast (Param.D u)))))
                           have q3 := Tropic.Step.prod_sign Mist.kit (DFunLike.coe (World.v (World.fin e)) (Nat.cast c.a)) (DFunLike.coe (World.v (World.fin e)) (Nat.cast (Param.D u))) (Tropic.Op.mul Mist.kit (DFunLike.coe (World.v
                             (World.fin e)) (Nat.cast c.a)) (DFunLike.coe (World.v (World.fin e)) (Nat.cast (Param.D u)))) rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                           have q4 := Iff.mpr (Tropic.Step.inv_good _ _ _ q2 true false) q3
                           have q6 := fun (q1 : ¬0 ≤ (DFunLike.coe (World.v (World.fin e)) (Nat.cast c.a) * DFunLike.coe (World.v (World.fin e)) (Nat.cast (Param.D u)))⁻¹ * (DFunLike.coe (World.v (World.fin e)) (Nat.cast c.a) * DFunLike.coe
                             (World.v (World.fin e)) (Nat.cast (Param.D u)))) => q1 (Tropic.Step.prod_sign _ _ _ _ rfl _ false q4 q3)
                           exact byContradiction q6)) (by (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 := DFunLike.coe (World.v (World.fin e)) (Nat.cast c.a)
                                                           let q3 := DFunLike.coe (World.v (World.fin e)) (Nat.cast (Param.D u))
                                                           let q4 := Tropic.Op.mul Mist.kit q2 q3
                                                           let q5 := Tropic.Op.inv Mist.kit q4
                                                           let q6 := Real.log q5
                                                           let q7 := Real.log q4
                                                           let q8 := Tropic.Op.add Mist.kit q6 q7
                                                           let q9 := Tropic.Op.mul Mist.kit q5 q4
                                                           let q10 := Real.log q9
                                                           let q11 := Tropic.Op.sub Mist.kit q8 q10
                                                           let q12 := Tropic.Step.one Mist.kit
                                                           let q13 := Tropic.Op.sub Mist.kit q10 (Real.log q12)
                                                           let q14 : (Tropic.Basis Mist.kit) := { base := 17, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 2
                                                                                                    (fun h => Tropic.Step.zero Mist.kit) fun h => q8)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q11) fun h => q10)
                                                             (Tropic.fork Mist.kit 6 (fun h => q13) fun h => Real.log q12)) }
                                                           have q15 := Tropic.spot_intro Mist.kit q14 2 (Tropic.Step.zero Mist.kit) 17 rfl rfl
                                                           have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 1 q7 17 rfl rfl) _ _ q15 (Mist.Rule.log_inv q4)
                                                           have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 1 q7 17 rfl rfl) _ _
                                                             (Tropic.spot_intro Mist.kit q14 3 q8 17 rfl rfl) rfl
                                                           have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
                                                           have q19 := Tropic.Lin.radd Mist.kit q14 q11 (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro Mist.kit q14 4 q11 17 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 17 5))
                                                             (Tropic.spot_intro Mist.kit q14 5 q10 17 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro Mist.kit q14 3 q8 17 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
                                                           have q20 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 17 3)))) q19
                                                           have q21 := Tropic.spot_intro Mist.kit q14 7 (Real.log q12) 17 rfl rfl
                                                           have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 6 q13 17 rfl rfl) _ _ q21 _ _ (Tropic.spot_intro Mist.kit q14 5 q10 17 rfl rfl) (Tropic.Op.subRow Mist.kit q10
                                                             (Real.log q12))
                                                           have q23 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 17 5)))) q22
                                                           have q24 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q23)
                                                           have q25 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                                           have q26 := Tropic.Lin.plus Mist.kit q14 true q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
                                                             (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
                                                             (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4))
                                                             (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6))
                                                             (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Lin.ofZero _ _ true q13 _ q24) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 17 2))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q15 q25)
                                                           have q34 := fun (q32 : ¬Tropic.Good Mist.kit true false q12) => Mist.Rule.bridge_np q3 q12 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q12) (@Mist.Ultra.nat _ _ _
                                                             (@World.instUltraComplexVFin p e) _)) q32 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                                                           have q35 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q5) true false
                                                           have q36 := Tropic.Step.prod_sign Mist.kit q2 q3 q4 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                                                           have q46 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q5) false false
                                                           have q52 := Tropic.Step.of_zero Mist.kit (Real.log q12) false Real.log_one
                                                           have q53 := Tropic.Lin.ofGood Mist.kit q14 true q13 false (Real.log q12) (Tropic.Pack.spot (Nat.pow 17 7)) q21 q52
                                                           have q62 := fun (q1 : ¬(q2 * q3)⁻¹ * (DFunLike.coe (World.v (World.fin e)) (Nat.cast c.a) * DFunLike.coe (World.v (World.fin e)) (Nat.cast (Param.D u))) ≤ 1) => have q31 := (fun
                                                             (q29 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q12)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q9 q12) q29) :); have q40 := (fun
                                                             (q28 : Tropic.Good Mist.kit false false q2) => have q37 := (Tropic.Step.prod_sign _ _ q3 q4 rfl _ false (Tropic.Step.of_zero Mist.kit q2 true q28) (@And.left _ _
                                                             (@Mist.Abs.basic _ _ _ _)) :); have q38 := (Tropic.Step.prod_sign _ _ _ _ rfl _ true (Iff.mpr q35 q36) q37 :); (Mist.Rule.bridge_pn q9 q12 false q31
                                                             (byContradiction q34) q38 :) :); have q45 := (fun (q41 : Tropic.Good Mist.kit false false q3) => have q42 := (Tropic.Step.prod_sign _ q2 _ q4 rfl false _ (@And.left _ _
                                                             (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q3 true q41) :); have q43 := (Tropic.Step.prod_sign _ _ _ _ rfl _ true (Iff.mpr q35 q36) q42 :);
                                                             (Mist.Rule.bridge_pn q9 q12 false q31 (byContradiction q34) q43 :) :); have q48 := (fun (q27 : Tropic.Good Mist.kit false false q5) => Tropic.Step.prod_nz Mist.kit q2 q3 q4
                                                             (@Eq.refl ℝ q4) q40 q45 (Iff.mp q46 q27) :); have q49 := (Tropic.Step.prod_nz Mist.kit q2 q3 q4 rfl q40 q45 :); have q50 := (Mist.Rule.log_mul _ _ _ rfl
                                                             (Tropic.Step.prod_nz _ _ _ _ rfl q48 q49) :); have q51 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro Mist.kit q14 4 q11 17 rfl rfl)
                                                             (Tropic.Step.of_zero Mist.kit q11 false q50) :); have q54 := (Tropic.Lin.plus Mist.kit q14 true q13 (Tropic.Pack.spot (Nat.pow 17 4)) q51 (Tropic.Pack.spot (Nat.pow 17 7)) q53 :);
                                                             have q60 := (fun (q55 : Tropic.Good Mist.kit true true q12) => have q56 := (Mist.Rule.bridge_nn q3 q12 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q12) (@Mist.Ultra.nat _ _ _
                                                             (@World.instUltraComplexVFin p e) _)) q55 :); have q57 := (Tropic.Step.prod_sign Mist.kit q2 q3 q4 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q56 :);
                                                             have q58 := (Tropic.Step.prod_sign _ _ _ _ rfl _ true (Iff.mpr q35 q36) q57 :); (Mist.Rule.bridge_pn q9 q12 false q31 (byContradiction q34) q58 :) :);
                                                             (Tropic.Lin.finish Mist.kit q14 true q13 true (Tropic.Pack.spot (Nat.pow 17 6)) (@Tropic.spot_intro _ _ 6 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5)))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot
                                                                (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q54) 0 (@Tropic.checked _ q14 _ 17 rfl rfl) (Mist.Rule.bridge_s q9 q12 false q31 q60) :)
                                                           exact byContradiction q62))

end Caliber

variable {E : Geo} {u : Param} {d j k : ℕ} [NeZero d] {P : Pt}

namespace Packet

lemma test_entry {H : Packet E d j} {w : World} {M : ℝ} (h : H.Budget w P M)
    (m : ℕ) [NeZero m] (x y : Leaf d j k) :
    w.v (H.test P m k x y) ≤
      (M ^ 650 * w.v m) ^ (j + (y.2.val - x.2.val)) := by
  rw [test, Matrix.smul_apply, flat_coeff, smul_eq_mul, map_mul, map_pow]
  have m0 := one_pos.trans_le h.one
  have hn : 0 ≤ M ^ 650 * w.v m := mul_nonneg (by positivity) (w.v.nonneg _)
  split
  · apply (mul_le_mul_of_nonneg_left (h.scaled m _ _ _) (pow_nonneg (w.v.nonneg _) _)).trans
    rw [← mul_assoc, ← mul_pow, pow_add, Jet.diff_val, mul_comm (w.v m)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (by positivity) (w.v.nonneg _)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                         rename_i qi1 _ _
                                                                         let q2 := DFunLike.coe (World.v w) (Nat.cast m)
                                                                         let q3 : ℝ := Tropic.Op.pow Mist.kit M 46
                                                                         let q4 := Real.log q2
                                                                         let q5 : ℝ := Tropic.Op.add Mist.kit (Real.log q3) q4
                                                                         let q6 : ℝ := Tropic.Op.mul Mist.kit q3 q2
                                                                         let q7 := Real.log q6
                                                                         let q8 : ℝ := Tropic.Op.sub Mist.kit q5 q7
                                                                         let q9 : ℝ := Tropic.Op.pow Mist.kit M 650
                                                                         let q10 : ℝ := Tropic.Op.add Mist.kit (Real.log q9) q4
                                                                         let q11 : ℝ := Tropic.Op.mul Mist.kit q9 q2
                                                                         let q12 := Real.log q11
                                                                         let q13 : ℝ := Tropic.Op.sub Mist.kit q10 q12
                                                                         let q14 : ℝ := Tropic.Op.sub Mist.kit q7 q12
                                                                         let q15 : ℝ := Tropic.Step.one Mist.kit
                                                                         let q16 : (Tropic.Basis Mist.kit) := { base := 3737, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                                                                                  (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => q4)) (Tropic.fork Mist.kit 3 (fun h => q5) (Tropic.fork Mist.kit 4
                                                                                                                  (fun h => q8) fun h => q7))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7
                                                                           (fun h => q10) fun h => q13)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q12) fun h => q14) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit
                                                                           (Real.log q15) (Real.log M)) fun h => Real.log q15))) }
                                                                         have q17 := Tropic.spot_intro Mist.kit q16 0 (Real.log q3) 3737 rfl rfl
                                                                         have q18 := Tropic.spot_intro Mist.kit q16 1 (Real.log M) 3737 rfl rfl
                                                                         have q19 := Tropic.Lin.rscale _ _ _ _ q17 _ _ q18 _ _ (Mist.Rule.log_pow M 46)
                                                                         have q20 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro Mist.kit q16 2 q4 3737 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 3 q5 3737 rfl rfl) rfl
                                                                         have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q20
                                                                         have q22 := Tropic.spot_intro Mist.kit q16 6 (Real.log q9) 3737 rfl rfl
                                                                         have q23 := Tropic.Lin.rscale _ _ _ _ q22 _ _ q18 _ _ (Mist.Rule.log_pow M 650)
                                                                         have q24 := Tropic.Lin.radd Mist.kit q16 q8 (Tropic.Pack.spot (Nat.pow 3737 4)) (Tropic.spot_intro Mist.kit q16 4 q8 3737 rfl rfl) q7 (Tropic.Pack.spot
                                                                           (Nat.pow 3737 5)) (Tropic.spot_intro Mist.kit q16 5 q7 3737 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 3737 3)) (Tropic.spot_intro Mist.kit q16 3 q5 3737 rfl rfl)
                                                                           (Tropic.Op.subRow Mist.kit q5 q7)
                                                                         have q25 := Tropic.Lin.rzNeg Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3737 4)) (Tropic.Pack.spot (Nat.pow 3737 5)))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3737 3)))) q24
                                                                         have q26 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q23)
                                                                         have q27 := Tropic.spot_intro Mist.kit q16 8 q13 3737 rfl rfl
                                                                         have q28 := Tropic.spot_intro Mist.kit q16 9 q12 3737 rfl rfl
                                                                         have q29 := Tropic.spot_intro Mist.kit q16 7 q10 3737 rfl rfl
                                                                         have q30 := Tropic.Lin.radd Mist.kit q16 q13 (Tropic.Pack.spot (Nat.pow 3737 8)) q27 q12 (Tropic.Pack.spot (Nat.pow 3737 9)) q28 q10 (Tropic.Pack.spot
                                                                           (Nat.pow 3737 7)) q29 (Tropic.Op.subRow Mist.kit q10 q12)
                                                                         have q31 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro Mist.kit q16 2 q4 3737 rfl rfl) _ _ q29 (@Eq.refl ℝ q10)
                                                                         have q32 := Tropic.Lin.rzNeg Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3737 6)) (Tropic.Pack.spot (Nat.pow 3737 2)))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3737 7)))) q31
                                                                         have q33 := Tropic.spot_intro Mist.kit q16 10 q14 3737 rfl rfl
                                                                         have q34 := Tropic.Lin.radd _ _ _ _ q33 _ _ q28 _ _ (Tropic.spot_intro Mist.kit q16 5 q7 3737 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q12)
                                                                         have q35 := Tropic.Lin.rzNeg Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3737 10)) (Tropic.Pack.spot (Nat.pow 3737 9)))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3737 5)))) q34
                                                                         have q36 := Tropic.spot_intro Mist.kit q16 11 (Tropic.Op.sub Mist.kit (Real.log q15) (Real.log M)) 3737 rfl rfl
                                                                         have q37 := Tropic.spot_intro Mist.kit q16 12 (Real.log q15) 3737 rfl rfl
                                                                         have q38 := Tropic.Op.subRow Mist.kit (Real.log q15) (Real.log M)
                                                                         have q39 := Tropic.Lin.rzTimes Mist.kit q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3737 11)) (Tropic.Pack.spot (Nat.pow 3737 1)))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3737 12)))) (Tropic.Lin.radd _ _ _ _ q36 _ _ q18 _ _ q37 q38) 604
                                                                         have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q32 _ q30) _ (Tropic.Lin.rzPlus _ _ _ q35 _ q39)
                                                                         have q41 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q40)
                                                                         let q44 : ℝ := Tropic.Op.sub Mist.kit q6 q11
                                                                         have q47 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Nat.cast m)
                                                                         have q48 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q11) false false (Tropic.Step.pow_even Mist.kit M q9 325 rfl) (And.left q47)
                                                                         have q68 := Tropic.Step.of_zero Mist.kit (Real.log q15) false Real.log_one
                                                                         have q69 := Tropic.Lin.ofGood Mist.kit q16 true q14 false (Real.log q15) (Tropic.Pack.spot (Nat.pow 3737 12)) q37 q68
                                                                         have q70 := Tropic.Lin.times Mist.kit q16 true q14 (Tropic.Pack.spot (Nat.pow 3737 12)) q69 604
                                                                         have q71 := @Iff.mp (1 ≤ M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 M)) (Tropic.Op.leSub Mist.kit q15 M) (@Budget.one _ _ _ _ qi1 _ _ _ h)
                                                                         have q72 := Mist.Rule.bridge_lr q15 M false q71 (Tropic.Step.pos_one Mist.kit)
                                                                         have q73 := Tropic.Lin.ofGood Mist.kit q16 true q14 true (Tropic.Op.sub Mist.kit (Real.log q15) (Real.log M)) (Tropic.Pack.spot (Nat.pow 3737 11)) q36 q72
                                                                         have q74 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3737 11))) q73 604
                                                                         have q75 := Tropic.Lin.plus Mist.kit q16 true q14 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 3737 12)) 604) q70 (Tropic.Pack.times (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 3737 11))) 604) q74
                                                                         have q81 := fun (q1 : (¬M ^ 46 * q2 ≤ M ^ 650 * q2 :)) => have q46 := (fun (q43 : Tropic.Good Mist.kit true true q44) => have q45 := (@Iff.mpr _
                                                                           (Tropic.Good Mist.kit true true q44) (Tropic.Op.leSub Mist.kit q6 q11) q43 :); (q1 q45 :) :); have q50 := (fun (q42 : Tropic.Good Mist.kit false false q3) =>
                                                                           have q49 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero Mist.kit q3 true q42) (And.left q47) :);
                                                                           (Mist.Rule.bridge_pn q6 q11 false q46 q48 q49 :) :); have q54 := (fun (q52 : ¬Tropic.Good Mist.kit true false q3) =>
                                                                           have q53 := (Tropic.Step.prod_sign _ _ _ _ rfl true false (Tropic.Step.sign_cover _ _ q52) (And.left q47) :); (Mist.Rule.bridge_pn q6 q11 false q46 q48 q53 :) :);
                                                                           have q56 := (fun (q51 : Tropic.Good Mist.kit false false q2) => have q55 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (byContradiction q54)
                                                                           (Tropic.Step.of_zero Mist.kit q2 true q51) :); (Mist.Rule.bridge_pn q6 q11 false q46 q48 q55 :) :); have q57 := (Tropic.Step.prod_nz Mist.kit q3 q2 q6
                                                                           (@Eq.refl ℝ q6) q50 q56 :); have q58 := (Tropic.Step.of_zero Mist.kit q8 false (Mist.Rule.log_mul _ _ _ rfl q57) :); have q59 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _
                                                                           (Tropic.spot_intro Mist.kit q16 4 q8 3737 rfl rfl) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ q41 (Tropic.Pack.spot (Nat.pow 3737 4)) q59 :); have q65 := (fun
                                                                           (q61 : Tropic.Good Mist.kit false false q9) => have q62 := (@Iff.mp (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false M)
                                                                           (Tropic.Step.pow_zero_link Mist.kit M q9 649 rfl) q61 :); have q63 := (@Iff.mpr (Tropic.Good Mist.kit false false q3) (Tropic.Good Mist.kit false false M)
                                                                           (Tropic.Step.pow_zero_link Mist.kit M q3 45 rfl) q62 :); have q64 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero Mist.kit q3 true q63)
                                                                           (And.left q47) :); (Mist.Rule.bridge_pn q6 q11 false q46 q48 q64 :) :); have q66 := (Tropic.Step.prod_nz Mist.kit q9 q2 q11 (@Eq.refl ℝ q11) q65 q56 :);
                                                                           have q67 := (Tropic.Step.of_zero Mist.kit q13 true (Mist.Rule.log_mul _ _ _ rfl q66) :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 3737 8))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q27 q67) _ q75 :); have q79 := (fun (q77 : Tropic.Good Mist.kit true true q11) =>
                                                                           Tropic.Step.prod_nz Mist.kit q9 q2 q11 (@Eq.refl ℝ q11) q65 q56 (Tropic.Step.sign_zero _ _ q48 q77) :);
                                                                           (Tropic.Lin.finish Mist.kit q16 true q14 true (Tropic.Pack.spot (Nat.pow 3737 10)) (@Tropic.spot_intro _ _ 10 _ 3737 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 3737 0)) 1)
                                                                              (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 3737 1)) 46)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3737 0))
                                                                              (Tropic.Pack.spot (Nat.pow 3737 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3737 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3737 4)) (Tropic.Pack.spot (Nat.pow 3737 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3737 3)))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 3737 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 3737 1)) 650)))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3737 6)) (Tropic.Pack.spot (Nat.pow 3737 2)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3737 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3737 8)) (Tropic.Pack.spot
                                                                              (Nat.pow 3737 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3737 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 3737 10)) (Tropic.Pack.spot (Nat.pow 3737 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3737 5))))) (Tropic.Pack.times
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3737 11)) (Tropic.Pack.spot (Nat.pow 3737 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 3737 12)))) 604)))) (Tropic.Pack.spot (Nat.pow 3737 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3737 8))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 3737 12)) 604) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3737 11))) 604))))
                                                                              (Tropic.Lin.plus _ _ _ _ _ q60 _ q76) 0 (@Tropic.checked _ q16 _ 3737 rfl rfl) (Mist.Rule.bridge_s q6 q11 false q46 q79) :)
                                                                         exact byContradiction q81)) _)
      (pow_nonneg hn _)
  · rw [map_zero,mul_zero]
    exact pow_nonneg hn _

lemma test_tri (H : Packet E d j) (P) (m : ℕ) [NeZero m] (x y : Leaf d j k)
    (hne : y.2 < x.2) : H.test P m k x y = 0 := by
  rw [test, Matrix.smul_apply, flat_coeff, if_neg (not_le_of_gt hne), smul_zero]

end Packet

namespace Caliber

variable (c : Caliber E u) {K : Amb} [NumberField K] [IsGalois ℚ K]
  (A : Arena E u K)

set_option maxHeartbeats 4000000 in
lemma arch_bound (hd : d ∣ u.D) (hj : Dyad j) (hp : P ∈ grid u.D)
    (e : AutC) (x y : Leaf d j k) :
    ‖e (((reference A hd).packet hj).test P c.m k x y)‖ ≤
      sharp u (j + (y.2.val:ℝ) - x.2.val) := by
  rcases lt_or_ge y.2 x.2 with h|h
  · rw [Packet.test_tri _ _ _ _ _ h, map_zero, norm_zero]
    exact (Real.exp_pos _).le
  apply (Packet.test_entry (c.arch_budget A hd hj hp e) c.m x y).trans
  rw [World.inf_nat]
  (suffices q0 : (15 * Nat.cast (Param.D u)) ^ 650 * Nat.cast c.m ≤ sharp u 1 → ((15 * Nat.cast (Param.D u)) ^ 650 * Nat.cast c.m) ^ (j + (y.2.val - x.2.val)) ≤ sharp u (Nat.cast j + Nat.cast y.2.val - Nat.cast x.2.val) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 13)
      let q3 : ℝ := Nat.cast (Param.D u)
      let q4 : ℝ := Nat.cast c.m
      let q5 : ℝ := Nat.cast u.t
      let q6 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q5
      let q7 : ℝ := Nat.cast (Param.r u)
      let q8 := Real.log q7
      have q17 := fun (q9 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q10 : HeckeWeil.Money.scale 10000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q12 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
        (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q9 :); have q13 := (HeckeWeil.Money.payLt _ _ _ _ _ _
        (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
        (@HeckeWeil.Money.payLeaf 0 48045692 _))) q10 :); have q16 := (fun (q11 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q14 := (HeckeWeil.Money.stepTL _ _ _ q13 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
        (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q11) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q12 q14) :) :);
        (HeckeWeil.Money.refuteLe _ _ q16 :)
      have q18 := HeckeWeil.Money.protectCut _ q17 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
      have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q20 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
        (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
      have q21 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q20
      have q22 := HeckeWeil.Money.NormLemma.tr _ _ _ q21 (@HeckeWeil.Money.NormLemma.ti1' _)
      have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q22
      have q24 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q23) (HeckeWeil.Money.NormLemma.rr q5)
      have q25 := HeckeWeil.Money.Translate.yes _ _ q24 (Param.t_big u)
      have q26 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q25
      let q28 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)
      have q31 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q28) _ (HeckeWeil.Money.payLeaf 0 1 q6)
      have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q8) _ q31
      have q33 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q6) _ (HeckeWeil.Money.payLeaf 1 1 q28)
      have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q8) _ q33
      have q39 := fun (q27 : q28 = q6) (q29 : q28 ≤ q8) => have q35 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q32 q34 (HeckeWeil.Money.flipEq _ _ q27) :); have q38 := (fun (q30 : q8 < q6) => have q36 := (HeckeWeil.Money.stepLT _ _ _
        (@HeckeWeil.Money.payLe 1 _ _ _ q28 q8 q34 (@HeckeWeil.Money.payLeft 1 _ _ _ q8 (@HeckeWeil.Money.payLeaf 1 1 q8)) q29) (@HeckeWeil.Money.payLt 0 _ _ _ q8 q6 (@HeckeWeil.Money.payLeft 1 _ _ _ q8
        (@HeckeWeil.Money.payLeaf 1 1 q8)) q32 q30) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q35 q36) :) :); (HeckeWeil.Money.refuteLt _ _ q38 :)
      have q40 := HeckeWeil.Money.NormLemma.ticomm q5 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q41 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q42 := HeckeWeil.Money.DB.rpPos _ q5 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q43 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q5)
      have q44 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q43
      have q45 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q44
      have q46 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) q45
      have q47 := HeckeWeil.Money.Translate.yes _ _ q46 (Param.r_eq u)
      have q48 := HeckeWeil.Money.DB.logPosLe _ _ q42 (HeckeWeil.Money.flipEq _ _ q47)
      have q49 := HeckeWeil.Money.protectCut _ q39 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41) q48
      have q50 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q6) _ _ _ (HeckeWeil.Money.Bridge.right q8) (HeckeWeil.Money.DB.mulPP _ _ q18 q26) q49
      let q52 := HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0 * q8
      have q54 := HeckeWeil.Money.DB.scaleSame 99999999999999999999999 0 q8
      have q57 := fun (q51 : q52 ≤ 0) => have q56 := (fun (q53 : 0 < q8) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.Same.pos q54 q53) q51 :); (HeckeWeil.Money.refuteLt _ _ q56 :)
      let q59 := HeckeWeil.Money.scale 1 q52
      let q60 := HeckeWeil.Money.scale 100000000000000000000000 q8
      let q66 := Real.log q5
      have q77 := HeckeWeil.Money.payLeaf 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
      have q78 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008859174760000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q77
      let q79 := Real.log q8
      let q80 := Real.log q52
      let q81 := HeckeWeil.Money.scale 20480000 q80
      let q82 := HeckeWeil.Money.scale 20480000 q79 + q81
      let q83 := HeckeWeil.Money.scale 20480000 (Real.log 1) + q82
      let q84 := Real.log q6
      let q85 := HeckeWeil.Money.scale 20480000 q84
      let q86 := HeckeWeil.Money.scale 20480000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q85
      let q87 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + q86
      let q88 := HeckeWeil.Money.scale 20480000 q66
      let q89 := q88 + HeckeWeil.Money.scale 20480000 (Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 471040000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))
      let q90 := q87 + q89
      have q91 := HeckeWeil.Money.payLeft _ _ _ q90 _ (HeckeWeil.Money.payLeft _ _ _ q83 _ q78)
      let q92 := HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008859174760000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q83
      let q93 := q92 + q90
      let q94 := HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008859174760000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q83
      have q95 := HeckeWeil.Money.payScale 20480000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q93 (q94 + q90) 1 q91
      have q96 := HeckeWeil.Money.payLeaf 20480000 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
      have q97 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008859174760000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q96
      have q98 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1) _ q97
      have q99 := HeckeWeil.Money.payLeft _ _ _ q90 _ (HeckeWeil.Money.payLeft _ _ _ q83 _ q98)
      have q100 := HeckeWeil.Money.payScale 20480000 1 q93 (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1 + (HeckeWeil.Money.scale 40960000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008859174760000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q83 + q90) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q99
      have q102 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have q103 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471040000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) _
        (HeckeWeil.Money.payRight _ _ _ q88 _ q102)
      have q104 := HeckeWeil.Money.payRight _ _ _ q92 _ (HeckeWeil.Money.payRight _ _ _ q87 _ q103)
      have q106 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log 1)
      have q107 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008859174760000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q82 _ q106)
      let q108 := q88 + HeckeWeil.Money.scale 40960000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have q109 := HeckeWeil.Money.payLeft _ _ _ (q87 + (q108 + (HeckeWeil.Money.scale 471040000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))))) _ q107
      have q112 := HeckeWeil.Money.payLeaf 0 471040000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
      have q113 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ q112
      have q114 := HeckeWeil.Money.payRight _ _ _ q87 _ (HeckeWeil.Money.payRight _ _ _ q108 _ q113)
      let q115 := HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008859174760000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 40960000 (Real.log 1) + q82)
      let q116 := q108 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))
      have q117 := HeckeWeil.Money.payScale 20480000 23 (q115 + (q87 + q116)) (q115 + (q87 + (q108 + (HeckeWeil.Money.scale 471040000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 0 (Real.log
        (HeckeWeil.Money.NormLemma.qp 8388607 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q115 _ q114)
      have q118 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))
      have q119 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 471040000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q118
      have q120 := HeckeWeil.Money.payRight _ _ _ q87 _ (HeckeWeil.Money.payRight _ _ _ q108 _ q119)
      have q121 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q117 (HeckeWeil.Money.payRight _ _ _ q115 _ q120)
      have q122 := HeckeWeil.Money.payRight _ _ _ q115 _ (@HeckeWeil.Money.payLeft 20480000 q87 _ q116 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q86 _ (@HeckeWeil.Money.payLeaf 20480000 20480000 _)))
      have q124 := HeckeWeil.Money.payLeaf 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008858703720000 471040000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q124
      have q126 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1) _ q125
      let q127 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + q86
      let q128 := q127 + q116
      have q129 := HeckeWeil.Money.payLeft _ _ _ q128 _ (HeckeWeil.Money.payLeft _ _ _ q83 _ q126)
      let q130 := HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008858703720000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q83
      have q131 := HeckeWeil.Money.payScale 20480000 23 (q130 + q128) (q92 + q128) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q129
      have q132 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q131 (HeckeWeil.Money.payLeft _ _ _ q128 _ q107)
      have q133 := HeckeWeil.Money.payRight _ _ _ q130 _ (@HeckeWeil.Money.payRight 20480000 q116 _ q127 _ (@HeckeWeil.Money.payRight 20480000 _ _ q108 _ (@HeckeWeil.Money.payRight 20480000 _ _ _ _ q118)))
      have q135 := HeckeWeil.Money.payLeaf 20480000 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0))
      let q136 := q108 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))
      have q137 := HeckeWeil.Money.payLeft _ _ _ q136 _ (HeckeWeil.Money.payLeft _ _ _ q86 _ q135)
      let q138 := HeckeWeil.Money.scale 0 q79
      have q139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008858703720000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 20480000 (Real.log 1) + (q138 + q81))) _ q137
      have q140 := HeckeWeil.Money.payLeft _ _ _ q81 _ (HeckeWeil.Money.payLeaf 0 20480000 q79)
      have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ q140
      have q142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008858703720000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q141
      have q143 := HeckeWeil.Money.payLeft _ _ _ (q127 + q136) _ q142
      have q144 := HeckeWeil.Money.payRight _ _ _ q138 _ (HeckeWeil.Money.payLeaf 20480000 20480000 q80)
      have q145 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log 1)) _ q144
      have q146 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008858703720000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q145
      have q147 := HeckeWeil.Money.payLeft _ _ _ (q87 + q136) _ q146
      have q150 := HeckeWeil.Money.payLeaf 0 20480000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
      have q151 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0))) _ (HeckeWeil.Money.payLeft _ _ _ q85 _ q150)
      let q152 := HeckeWeil.Money.scale 0 q66 + HeckeWeil.Money.scale 40960000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      let q153 := q152 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0)))
      let q154 := HeckeWeil.Money.scale 40960000 q80
      let q155 := HeckeWeil.Money.scale 20480000 (Real.log 1) + (q138 + q154)
      let q156 := HeckeWeil.Money.scale 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008858703720000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q155
      have q157 := HeckeWeil.Money.payRight _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q153 _ q151)
      have q158 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
        (HeckeWeil.Money.payLeaf 0 20480000 q66)
      have q159 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ q158
      have q160 := HeckeWeil.Money.payRight _ _ _ q156 _ (HeckeWeil.Money.payRight _ _ _ q87 _ q159)
      have q161 := HeckeWeil.Money.payRight 20480000 q85 (HeckeWeil.Money.scale 40960000 q84) (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q84 (HeckeWeil.Money.payLeaf 20480000 20480000 q84)
      have q162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0))) _ q161
      have q163 := HeckeWeil.Money.payRight _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q153 _ q162)
      have q166 := HeckeWeil.Money.payLeaf 0 1419468800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1
      have q167 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008858703720000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q166
      let q168 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 40960000 q84)
      let q169 := q168 + q153
      have q170 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payLeft _ _ _ q155 _ q167)
      let q171 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008858703720000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q155 + q169
      have q172 := HeckeWeil.Money.payScale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000885888804 6931 q171 (q156 + q169) 1 q170
      have q173 := HeckeWeil.Money.payLeaf 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008858703720000 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008858888040000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q174 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q173
      have q175 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q174
      have q176 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payLeft _ _ _ q155 _ q175)
      let q177 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017717591760000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q155 + q169
      have q178 := HeckeWeil.Money.payScale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000885888804 10000 q171 q177 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q176
      have q179 := HeckeWeil.Money.payLeaf 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008859981690000 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008857610070000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q180 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q179
      have q181 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q180
      have q182 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payLeft _ _ _ q155 _ q181)
      let q183 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008859981690000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q155 + q169
      have q184 := HeckeWeil.Money.payScale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000885761007 10000 q183 q177 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q182
      have q185 := HeckeWeil.Money.payLeaf 0 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1
      have q186 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008859981690000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q185
      have q187 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payLeft _ _ _ q155 _ q186)
      let q188 := HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008859981690000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q155 + q169
      have q189 := HeckeWeil.Money.payScale 204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000885761007 6932 q183 q188 1 q187
      have q191 := HeckeWeil.Money.payLeaf 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008858888040000 1093650000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q192 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q191
      have q193 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1) _ q192
      have q194 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payLeft _ _ _ q155 _ q193)
      let q195 := HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008858888040000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q155
      let q196 := q195 + q169
      have q197 := HeckeWeil.Money.payScale 115000 9510 q196 q188 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q194
      have q198 := HeckeWeil.Money.payRight _ _ _ q195 _ (@HeckeWeil.Money.payRight 471040000 q153 _ q168 _ (@HeckeWeil.Money.payRight 471040000 _ _ q152 _ (@HeckeWeil.Money.payLeft 471040000 _ _ _ _ q112)))
      have q199 := HeckeWeil.Money.payScale 115000 4096 q196 (q195 + (q168 + (q152 + (HeckeWeil.Money.scale 471040000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 8388607 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q198
      have q200 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q66) _ q102
      have q201 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 471040000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0))) _ q200
      have q202 := HeckeWeil.Money.payRight _ _ _ q195 _ (HeckeWeil.Money.payRight _ _ _ q168 _ q201)
      have q203 := HeckeWeil.Money.payRight _ _ _ q195 _ (@HeckeWeil.Money.payRight 20480000 _ q89 q168 q66 (@HeckeWeil.Money.payLeft 20480000 _ _ _ q66 (@HeckeWeil.Money.payLeft 20480000 _ q88 _ q66
        (HeckeWeil.Money.payLeaf 0 20480000 q66))))
      have q205 := HeckeWeil.Money.payLeft _ _ _ q154 _ (HeckeWeil.Money.payLeaf 0 20480000 q79)
      have q206 := HeckeWeil.Money.payRight 20480000 (q138 + q154) (HeckeWeil.Money.scale 20480000 q79 + q154) (HeckeWeil.Money.scale 20480000 (Real.log 1)) q79 q205
      have q207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008858888040000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q206
      let q208 := HeckeWeil.Money.scale 20480000 (Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0)) + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q85) + q89
      have q210 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 q79) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q80)
      have q211 := HeckeWeil.Money.payRight 20480000 q82 (HeckeWeil.Money.scale 20480000 q79 + q154) (HeckeWeil.Money.scale 20480000 (Real.log 1)) q80 q210
      have q212 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008858888040000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q211
      have q213 := HeckeWeil.Money.payLeaf 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008858888040000 286720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q214 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20480000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q213
      have q215 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1) _ q214
      have q216 := HeckeWeil.Money.payLeft _ _ _ q208 _ (HeckeWeil.Money.payLeft _ _ _ q83 _ q215)
      have q217 := HeckeWeil.Money.payScale 20480000 14 (HeckeWeil.Money.scale 1419673600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006140095300524 1 + (HeckeWeil.Money.scale 20480000
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008858888040000
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q83 + q208) (q94 + q208) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q216
      have q218 := HeckeWeil.Money.payRight _ _ _ q94 _ (@HeckeWeil.Money.payLeft 20480000 _ q87 q89 _ q151)
      have q224 := fun (q58 : q59 = q60 → q28 = q6 → 0 < q52 → q8 ≤ q28 → 0 < q6) (q61 : q52 ≤ HeckeWeil.Money.scale 16384 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q62 : q6 ≤ q8) (q63 : q8 ≤ q28) (q64 : q28 = q6) (q65 : Real.log
        (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q66) (q67 : HeckeWeil.Money.scale 9510 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) (q68 : Real.log (HeckeWeil.Money.NormLemma.qp 8388607 0) = HeckeWeil.Money.scale 23 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q69 : Real.log (HeckeWeil.Money.NormLemma.qp 99999999999999999999999 0) = HeckeWeil.Money.scale 23 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log
        (HeckeWeil.Money.NormLemma.qp 8388607 0)) (q70 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q71 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))) (q72 : Real.log 1 = 0) (q73 : Real.log (Real.exp
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
        (q74 : HeckeWeil.Money.scale 1
        (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
        (q75 : q59 = q60) => have q101 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q95 q100 (@HeckeWeil.Money.flipEq _ _ q74) :); have q105 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q99 q104 (@HeckeWeil.Money.flipEq _ _ q73) :);
        have q110 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 20480000 _) q109 (HeckeWeil.Money.flipEq _ _ q72) :); have q111 := (HeckeWeil.Money.stepLL _ _ _ q101 (HeckeWeil.Money.stepLL _ _ _ q105 q110) :);
        have q123 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q121 q122 (@HeckeWeil.Money.flipEq _ _ q69) :); have q134 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q132 q133 (@HeckeWeil.Money.flipEq _ _ q68) :);
        have q190 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q172 q178 q71) (HeckeWeil.Money.payLt _ _ _ _ _ _ q184 q189 q70) :); have q204 := (HeckeWeil.Money.stepLL _ _ _
        (HeckeWeil.Money.payLe _ _ _ _ _ _ q197 q199 q67) (HeckeWeil.Money.payLe _ _ _ _ _ _ q202 q203 q65) :); have q223 := (fun (q76 : 0 < q52) => have q148 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q139 q143) q147 (@HeckeWeil.Money.flipEq q80 _ (@HeckeWeil.Money.DB.mulLogP _ q8 q76)) :); have q149 := (HeckeWeil.Money.stepLL _ _ _ q123 (HeckeWeil.Money.stepLL _ _ _ q134 q148) :);
        have q164 := (HeckeWeil.Money.DB.mulLogP _ _ (q58 q75 q64 q76 q63) :); have q165 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q157 q160) q163 (HeckeWeil.Money.flipEq _ _ q164) :);
        have q209 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 20480000 _ _ q195 q84 (@HeckeWeil.Money.payLeft 20480000 _ q168 q89 q84 q162)) (HeckeWeil.Money.payLeft _ _ _ q208 _ q207)
        (@HeckeWeil.Money.Bridge.cmpLe _ q6 q84 (HeckeWeil.Money.Bridge.right q6) _ q8 q79 (HeckeWeil.Money.Bridge.right q8) (q58 q75 q64 q76 q63) q62) :); have q219 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payLeft _ _ _ q208 _ q212) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q217 q218) (@HeckeWeil.Money.Bridge.cmpLe _ q52 q80 (@HeckeWeil.Money.Bridge.right q52) _ _ _ (@HeckeWeil.Money.Bridge.dyadic _ _ _
        (@HeckeWeil.Money.Bridge.right _) 14) q76 q61) :); have q220 := (HeckeWeil.Money.stepLL _ _ _ q204 (HeckeWeil.Money.stepLL _ _ _ q209 q219) :); have q221 := (HeckeWeil.Money.stepTL _ _ _
        (HeckeWeil.Money.stepLT _ _ _ q165 q190) q220 :); have q222 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q111 q149) q221 :); (HeckeWeil.Money.crash _ q222 :) :); (HeckeWeil.Money.refuteLt _ _ q223 :)
      let q230 := HeckeWeil.Money.scale 0 q52
      let q231 := HeckeWeil.Money.scale 100000000000000000000000 q6
      let q232 := q231 + HeckeWeil.Money.scale 100000000000000000000000 q28
      let q233 := q60 + q230 + q232
      have q234 := HeckeWeil.Money.payScale 1 1 q233 (q60 + q59 + q232) q52 (@HeckeWeil.Money.payLeft 1 _ _ _ q52 (@HeckeWeil.Money.payRight 1 _ q59 q60 q52 (@HeckeWeil.Money.payLeaf 0 1 q52)))
      let q235 := HeckeWeil.Money.scale 200000000000000000000000 q8 + q230
      have q236 := HeckeWeil.Money.payScale 1 100000000000000000000000 q233 (q235 + q232) q8 (@HeckeWeil.Money.payLeft 100000000000000000000000 _ _ q232 q8 (@HeckeWeil.Money.payLeft 100000000000000000000000 q60 _ q230 q8
        (@HeckeWeil.Money.payLeaf 100000000000000000000000 100000000000000000000000 q8)))
      have q238 := HeckeWeil.Money.payLeaf 0 100000000000000000000000 q28
      have q239 := HeckeWeil.Money.payRight _ _ _ q235 _ (HeckeWeil.Money.payRight _ _ _ q231 _ q238)
      have q240 := HeckeWeil.Money.payLeaf 100000000000000000000000 100000000000000000000000 q6
      let q241 := HeckeWeil.Money.scale 0 q28
      have q242 := HeckeWeil.Money.payRight _ _ _ q235 _ (HeckeWeil.Money.payLeft _ _ _ q241 _ q240)
      let q244 := HeckeWeil.Money.scale 200000000000000000000000 q6 + q241
      have q245 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200000000000000000000000 q8) _ (HeckeWeil.Money.payLeaf 0 1 q52)
      have q251 := fun (q225 : q59 = q60) (q226 : q28 = q6) (q227 : 0 < q52) (q228 : q8 ≤ q28) => have q237 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q234 q236 (HeckeWeil.Money.weakenEq _ _ q225) :);
        have q243 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q239 q242 (HeckeWeil.Money.weakenEq _ _ q226) :); have q246 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payZero 1 (q235 + q244))
        (HeckeWeil.Money.payLeft _ _ _ q244 _ q245) q227 :); have q247 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100000000000000000000000 _ _ _ q8 (@HeckeWeil.Money.payLeft 100000000000000000000000 q60 _ q59 q8
        (@HeckeWeil.Money.payLeaf 100000000000000000000000 100000000000000000000000 q8))) (@HeckeWeil.Money.payRight 100000000000000000000000 _ q232 _ q28 (HeckeWeil.Money.payRight _ _ _ q231 _ q238)) q228 :); have q250 := (fun
        (q229 : q6 ≤ 0) => have q248 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100000000000000000000000 _ _ _ q6 _ (@HeckeWeil.Money.payRight 100000000000000000000000 _ q244 _ q6 (HeckeWeil.Money.payLeft _ _ _ q241 _ q240))
        (@HeckeWeil.Money.payZero 100000000000000000000000 _) q229) q247 :); have q249 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q237 q243) (HeckeWeil.Money.stepTL _ _ _ q246 q248) :);
        (HeckeWeil.Money.crash _ q249 :) :); (HeckeWeil.Money.refuteLe _ _ q250 :)
      let q254 := Real.log (Real.exp q52)
      let q256 := HeckeWeil.Money.NormLemma.qp 14 0 * q3
      let q257 := q256 ^ 650
      let q258 := Real.log q257
      let q259 := Real.log q256
      let q261 := HeckeWeil.Money.NormLemma.qp 99999999999999999999 0 * q8
      let q263 := Real.log (Real.exp q261)
      let q265 := Real.log (q7 ^ 20000000000)
      let q268 := q4 * q257
      let q269 := Real.log q268
      let q270 := Real.log q4
      let q272 := Real.log q3
      have q281 := HeckeWeil.Money.payLeaf 0 25000003250000000000000000000000000 q8
      have q282 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16609298110261939554884 1) _ q281
      let q283 := HeckeWeil.Money.scale 250000000000000 q261
      let q284 := HeckeWeil.Money.scale 250000000000000 q52 + q283
      let q285 := HeckeWeil.Money.scale 250000000000000 q254
      let q286 := HeckeWeil.Money.scale 162500000000000000 q259 + HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0))
      let q287 := HeckeWeil.Money.scale 23964418087297129890000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q285 + q286
      have q288 := HeckeWeil.Money.payLeft _ _ _ q287 _ (HeckeWeil.Money.payLeft _ _ _ q284 _ q282)
      let q289 := HeckeWeil.Money.scale 162500000000000000 q272
      let q290 := HeckeWeil.Money.scale 250000000000000 q258
      let q291 := q289 + q290
      let q292 := HeckeWeil.Money.scale 250000000000000 q269 + HeckeWeil.Money.scale 250000000000000 q270
      let q293 := q291 + q292
      let q294 := HeckeWeil.Money.scale 250000000000000 q263
      let q295 := HeckeWeil.Money.scale 162500000000000000 q265
      let q296 := q294 + q295
      let q297 := q296 + (HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
      let q298 := q293 + q297
      let q299 := HeckeWeil.Money.scale 16609298110261939554884 1 + HeckeWeil.Money.scale 0 q8
      let q300 := q299 + q284 + q287 + q298
      let q301 := HeckeWeil.Money.scale 25000003250000000000000000000000000 q8
      let q302 := HeckeWeil.Money.scale 16609298110261939554884 1 + q301
      let q303 := q302 + q284
      let q304 := q303 + q287 + q298
      have q305 := HeckeWeil.Money.payScale 250000032500 100000000000000000000000 q300 q304 q8 (HeckeWeil.Money.payLeft _ _ _ q298 _ q288)
      have q306 := HeckeWeil.Money.payLeft _ _ _ q287 _ (@HeckeWeil.Money.payRight 250000032500 q284 _ q299 q52 (@HeckeWeil.Money.payLeft 250000032500 _ _ q283 q52 (@HeckeWeil.Money.payLeaf 250000000000000 250000032500 q52)))
      have q307 := HeckeWeil.Money.payScale 250000032500 1 q300 (q299 + (HeckeWeil.Money.scale 250250000032500 q52 + q283) + q287 + q298) q52 (HeckeWeil.Money.payLeft _ _ _ q298 _ q306)
      have q309 := HeckeWeil.Money.payLeft _ _ _ q287 _ (@HeckeWeil.Money.payRight 250000000000000 _ _ q299 q52 (@HeckeWeil.Money.payLeft 250000000000000 _ _ q283 q52 (@HeckeWeil.Money.payLeaf 250000032500 250000000000000 q52)))
      have q310 := HeckeWeil.Money.payLeaf 250000000000000 250000000000000 q254
      have q311 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 23964418087297129890000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q310
      let q312 := HeckeWeil.Money.scale 250000032500 q52
      let q313 := q312 + q283
      let q314 := q299 + q313
      have q315 := HeckeWeil.Money.payRight _ _ _ q314 _ (HeckeWeil.Money.payLeft _ _ _ q286 _ q311)
      have q317 := HeckeWeil.Money.payLeft _ _ _ q297 _ (@HeckeWeil.Money.payLeft 250000000000000 _ q291 q292 q258 (@HeckeWeil.Money.payRight 250000000000000 _ q290 q289 q258 (@HeckeWeil.Money.payLeaf 0 250000000000000 q258)))
      let q318 := HeckeWeil.Money.scale 500000000000000 q254
      let q319 := HeckeWeil.Money.scale 23964418087297129890000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q318
      let q320 := q319 + q286
      let q321 := q314 + q320
      have q322 := HeckeWeil.Money.payRight _ _ _ q314 _ (@HeckeWeil.Money.payRight 162500000000000000 q286 _ q319 q259 (@HeckeWeil.Money.payLeft 162500000000000000 _ _ _ q259
        (@HeckeWeil.Money.payLeaf 162500000000000000 162500000000000000 q259)))
      let q323 := q289 + HeckeWeil.Money.scale 0 q258
      let q324 := q323 + q292
      let q325 := q324 + q297
      let q326 := HeckeWeil.Money.scale 325000000000000000 q259
      let q327 := q319 + (q326 + HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0)))
      let q328 := q314 + q327 + q325
      have q329 := HeckeWeil.Money.payScale 250000000000000 650 (q321 + q325) q328 q259 (HeckeWeil.Money.payLeft _ _ _ q325 _ q322)
      have q331 := HeckeWeil.Money.payLeft _ _ _ q327 _ (@HeckeWeil.Money.payRight 250000000000000 _ q313 q299 q261 (@HeckeWeil.Money.payRight 250000000000000 _ q283 q312 q261 (@HeckeWeil.Money.payLeaf 0 250000000000000 q261)))
      let q332 := q312 + HeckeWeil.Money.scale 0 q261
      let q333 := q299 + q332 + q327 + q325
      have q334 := HeckeWeil.Money.payScale 250000000000000 1 q333 q328 q261 (HeckeWeil.Money.payLeft _ _ _ q325 _ q331)
      have q335 := HeckeWeil.Money.payLeft _ _ _ q327 _ (@HeckeWeil.Money.payLeft 25000000000000000000000000000000000 q299 _ q332 q8 (@HeckeWeil.Money.payRight 25000000000000000000000000000000000 _ _ _ q8
        (@HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000 q8)))
      let q336 := HeckeWeil.Money.scale 16609298110261939554884 1 + HeckeWeil.Money.scale 25000000000000000000000000000000000 q8
      let q337 := q336 + q332 + q327
      have q338 := HeckeWeil.Money.payScale 250000000000000 100000000000000000000 q333 (q337 + q325) q8 (HeckeWeil.Money.payLeft _ _ _ q325 _ q335)
      have q341 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _
        (@HeckeWeil.Money.payLeft 250000000000000 _ q294 q295 q263 (@HeckeWeil.Money.payLeaf 0 250000000000000 q263))
      have q342 := HeckeWeil.Money.payRight _ _ _ q337 _ (HeckeWeil.Money.payRight _ _ _ q324 _ q341)
      have q343 := HeckeWeil.Money.payRight _ _ _ q336 _ (@HeckeWeil.Money.payRight 250000000000000 _ q283 q312 q261 (@HeckeWeil.Money.payLeaf 0 250000000000000 q261))
      let q344 := HeckeWeil.Money.scale 0 q263
      have q345 := HeckeWeil.Money.payLeft _ _ _ (q324 + (q344 + q295 + (HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 162500000000000000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 2 0))))) _ (HeckeWeil.Money.payLeft _ _ _ q327 _ q343)
      have q347 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _
        (@HeckeWeil.Money.payRight 162500000000000000 _ q295 q344 q265 (@HeckeWeil.Money.payLeaf 0 162500000000000000 q265))
      let q348 := q336 + q313 + q327
      have q349 := HeckeWeil.Money.payRight _ _ _ q348 _ (HeckeWeil.Money.payRight _ _ _ q324 _ q347)
      have q350 := HeckeWeil.Money.payLeaf 25000000000000000000000000000000000 3250000000000000000000000000 q8
      have q351 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 16609298110261939554884 1) _ q350
      have q352 := HeckeWeil.Money.payLeft _ _ _ q327 _ (HeckeWeil.Money.payLeft _ _ _ q313 _ q351)
      let q353 := HeckeWeil.Money.scale 0 q265
      let q354 := q344 + q353
      let q355 := q324 + (q354 + (HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))
      let q356 := q302 + q313
      have q357 := HeckeWeil.Money.payScale 162500000000000000 20000000000 (q348 + q355) (q356 + q327 + q355) q8 (HeckeWeil.Money.payLeft _ _ _ q355 _ q352)
      have q359 := HeckeWeil.Money.payLeaf 0 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0))
      have q360 := HeckeWeil.Money.payRight _ _ _ q319 _ (HeckeWeil.Money.payRight _ _ _ q326 _ q359)
      have q361 := HeckeWeil.Money.payLeft _ _ _ q355 _ (HeckeWeil.Money.payRight _ _ _ q356 _ q360)
      have q362 := HeckeWeil.Money.payLeaf 162500000000000000 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))
      have q363 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q362
      have q364 := HeckeWeil.Money.payRight _ _ _ q324 _ (HeckeWeil.Money.payRight _ _ _ q354 _ q363)
      let q365 := q356 + (q319 + (q326 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0))))
      have q366 := HeckeWeil.Money.payScale 162500000000000000 1 (q365 + q355) (q365 + (q324 + (q354 + (HeckeWeil.Money.scale 325000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 162500000000000000
        (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))) (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) (HeckeWeil.Money.payRight _ _ _ q365 _ q364)
      have q367 := HeckeWeil.Money.payLeaf 162500000000000000 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
      have q368 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 325000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0))) _ q367
      have q369 := HeckeWeil.Money.payRight _ _ _ q324 _ (HeckeWeil.Money.payRight _ _ _ q354 _ q368)
      have q370 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q366 (HeckeWeil.Money.payRight _ _ _ q365 _ q369)
      have q372 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 250000000000000 q270) _ (HeckeWeil.Money.payLeaf 0 250000000000000 q269)
      let q373 := q354 + (HeckeWeil.Money.scale 325000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 325000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
      have q374 := HeckeWeil.Money.payLeft _ _ _ q373 _ (HeckeWeil.Money.payRight _ _ _ q323 _ q372)
      have q375 := HeckeWeil.Money.payLeaf 250000000000000 250000000000000 q270
      let q376 := HeckeWeil.Money.scale 0 q269
      have q377 := HeckeWeil.Money.payRight _ _ _ q323 _ (HeckeWeil.Money.payRight _ _ _ q376 _ q375)
      have q378 := HeckeWeil.Money.payRight _ _ _ q365 _ (HeckeWeil.Money.payLeft _ _ _ q373 _ q377)
      have q379 := HeckeWeil.Money.payRight _ _ _ q289 _ (HeckeWeil.Money.payLeaf 0 250000000000000 q258)
      let q380 := q376 + HeckeWeil.Money.scale 500000000000000 q270
      have q381 := HeckeWeil.Money.payLeft _ _ _ q373 _ (HeckeWeil.Money.payLeft _ _ _ q380 _ q379)
      have q382 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q378 (HeckeWeil.Money.payRight _ _ _ q365 _ q381)
      have q385 := HeckeWeil.Money.payLeaf 162500000000000000 162500000000000000 q259
      have q386 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 14 0))) _ q385
      have q387 := HeckeWeil.Money.payRight _ _ _ q356 _ (HeckeWeil.Money.payRight _ _ _ q319 _ q386)
      let q388 := q291 + q380 + q373
      have q389 := HeckeWeil.Money.payLeft _ _ _ q388 _ (@HeckeWeil.Money.payRight 162500000000000000 _ q320 q356 _ (@HeckeWeil.Money.payRight 162500000000000000 _ q286 q319 _ (@HeckeWeil.Money.payRight 162500000000000000 _ _ _ _ q359)))
      have q390 := HeckeWeil.Money.payLeft _ _ _ q373 _ (@HeckeWeil.Money.payLeft 162500000000000000 q291 _ q380 q272 (@HeckeWeil.Money.payLeft 162500000000000000 q289 _ q290 q272
        (@HeckeWeil.Money.payLeaf 162500000000000000 162500000000000000 q272)))
      let q391 := q356 + q320
      have q392 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q389 (HeckeWeil.Money.payRight _ _ _ q391 _ q390)
      have q394 := HeckeWeil.Money.payLeft _ _ _ q320 _ (@HeckeWeil.Money.payLeft 16609298110261939554884 _ q302 q313 _ (@HeckeWeil.Money.payLeft 16609298110261939554884 _ _ q301 _ (@HeckeWeil.Money.payLeaf 0 16609298110261939554884 _)))
      let q395 := HeckeWeil.Money.scale 325000000000000000 q272 + q290
      let q396 := q395 + q380
      let q397 := q396 + q373
      let q398 := HeckeWeil.Money.scale 0 1 + q301 + q313
      let q399 := q398 + q320 + q397
      have q400 := HeckeWeil.Money.payScale 2396378316298072364 6931 q399 (q391 + q397) 1 (HeckeWeil.Money.payLeft _ _ _ q397 _ q394)
      have q401 := HeckeWeil.Money.payRight _ _ _ q398 _ (@HeckeWeil.Money.payLeft 23963783162980723640000 q319 _ q286 _ (@HeckeWeil.Money.payLeft 23963783162980723640000 _ _ q318 _
        (@HeckeWeil.Money.payLeaf 23964418087297129890000 23963783162980723640000 _)))
      let q402 := q398 + (HeckeWeil.Money.scale 47928201250277853530000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q318 + q286) + q397
      have q403 := HeckeWeil.Money.payScale 2396378316298072364 10000 q399 q402 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q397 _ q401)
      have q405 := HeckeWeil.Money.payLeaf 23967875066980191160000 23960326183297662370000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q406 := HeckeWeil.Money.payLeft _ _ _ q286 _ (HeckeWeil.Money.payLeft _ _ _ q318 _ q405)
      have q407 := HeckeWeil.Money.payLeft _ _ _ q397 _ (HeckeWeil.Money.payRight _ _ _ q398 _ q406)
      let q408 := HeckeWeil.Money.scale 23967875066980191160000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q318 + q286
      let q409 := q398 + q408 + q397
      have q410 := HeckeWeil.Money.payScale 2396032618329766237 10000 q409 q402 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q407
      have q411 := HeckeWeil.Money.payLeft _ _ _ q408 _ (@HeckeWeil.Money.payLeft 16609298110261939554884 _ q302 q313 _ (@HeckeWeil.Money.payLeft 16609298110261939554884 _ _ q301 _ (@HeckeWeil.Money.payLeaf 0 16609298110261939554884 _)))
      let q412 := q356 + q408
      let q413 := q412 + q397
      have q414 := HeckeWeil.Money.payScale 2396032618329766237 6932 q409 q413 1 (HeckeWeil.Money.payLeft _ _ _ q397 _ q411)
      have q415 := HeckeWeil.Money.payRight _ _ _ q412 _ (@HeckeWeil.Money.payRight 162500000000000000 _ q373 q396 _ (@HeckeWeil.Money.payRight 162500000000000000 _ _ q354 _ (@HeckeWeil.Money.payLeft 162500000000000000 _ _ _ _ q362)))
      let q416 := q354 + (HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 325000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))
      let q417 := q396 + q416
      let q418 := q412 + q417
      have q419 := HeckeWeil.Money.payScale 39672851562500 4096 q418 q413 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) q415
      have q420 := HeckeWeil.Money.payLeaf 23967875066980191160000 377328491210937500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q421 := HeckeWeil.Money.payLeft _ _ _ q286 _ (HeckeWeil.Money.payLeft _ _ _ q318 _ q420)
      have q422 := HeckeWeil.Money.payLeft _ _ _ q417 _ (HeckeWeil.Money.payRight _ _ _ q356 _ q421)
      have q423 := HeckeWeil.Money.payScale 39672851562500 9511 q418 (q356 + (HeckeWeil.Money.scale 23968252395471402097500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q318 + q286) + q417) (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) q422
      have q425 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 23968252395471402097500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q310
      have q426 := HeckeWeil.Money.payRight _ _ _ q356 _ (HeckeWeil.Money.payLeft _ _ _ q286 _ q425)
      let q427 := q356 + (HeckeWeil.Money.scale 23968252395471402097500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q285 + q286)
      have q428 := HeckeWeil.Money.payRight _ _ _ q427 _ (@HeckeWeil.Money.payLeft 250000000000000 q396 _ q416 q269 (@HeckeWeil.Money.payRight 250000000000000 q380 _ q395 q269 (@HeckeWeil.Money.payLeft 250000000000000 q376 _ _ q269
        (HeckeWeil.Money.payLeaf 0 250000000000000 q269))))
      have q430 := HeckeWeil.Money.payRight _ _ _ q427 _ (@HeckeWeil.Money.payLeft 250000000000000 _ _ q416 q270 (@HeckeWeil.Money.payRight 250000000000000 q292 _ q395 q270 (@HeckeWeil.Money.payRight 250000000000000 _ _ _ q270 q375)))
      have q431 := HeckeWeil.Money.payLeft _ _ _ q353 _ (HeckeWeil.Money.payLeaf 0 250000000000000 q263)
      have q432 := HeckeWeil.Money.payLeft 250000000000000 q354 (q294 + q353) (HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 325000000000000000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 2 0))) q263 q431
      have q433 := HeckeWeil.Money.payRight _ _ _ (q395 + q292) _ q432
      have q435 := HeckeWeil.Money.payLeaf 162500000000000000 162500000000000000 q272
      have q436 := HeckeWeil.Money.payLeft _ _ _ q292 _ (HeckeWeil.Money.payLeft _ _ _ q290 _ q435)
      have q437 := HeckeWeil.Money.payLeft _ _ _ (q294 + q353 + (HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 325000000000000000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 2 0)))) _ q436
      have q438 := HeckeWeil.Money.payLeaf 0 162500000000000000 q265
      have q439 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 325000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _
        (HeckeWeil.Money.payRight _ _ _ q294 _ q438)
      have q440 := HeckeWeil.Money.payRight _ _ _ q427 _ (HeckeWeil.Money.payRight _ _ _ q293 _ q439)
      have q442 := HeckeWeil.Money.payLeaf 23964160491471934577500 4091903999467520000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q443 := HeckeWeil.Money.payLeft _ _ _ q286 _ (HeckeWeil.Money.payLeft _ _ _ q285 _ q442)
      let q444 := q293 + (q296 + (HeckeWeil.Money.scale 162500000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + HeckeWeil.Money.scale 325000000000000000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))
      have q445 := HeckeWeil.Money.payLeft _ _ _ q444 _ (HeckeWeil.Money.payRight _ _ _ q356 _ q443)
      let q446 := HeckeWeil.Money.scale 23964160491471934577500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q285 + q286
      have q447 := HeckeWeil.Money.payScale 249749999967500 16384 (q356 + q446 + q444) (q427 + q444) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q445
      have q448 := HeckeWeil.Money.payRight _ _ _ q302 _ (@HeckeWeil.Money.payLeft 249749999967500 q312 _ q283 q52 (@HeckeWeil.Money.payLeaf 250000032500 249749999967500 q52))
      have q449 := HeckeWeil.Money.payLeft _ _ _ q444 _ (HeckeWeil.Money.payLeft _ _ _ q446 _ q448)
      let q450 := q303 + q446
      have q451 := HeckeWeil.Money.payRight _ _ _ q450 _ (@HeckeWeil.Money.payRight 162500000000000000 q297 _ q293 _ (@HeckeWeil.Money.payRight 162500000000000000 _ _ q296 _ (@HeckeWeil.Money.payRight 162500000000000000 _ _ _ _ q367)))
      let q452 := q450 + q298
      have q453 := HeckeWeil.Money.payScale 39672851562500 4096 q452 (q450 + q444) (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) q451
      have q454 := HeckeWeil.Money.payLeaf 23964160491471934577500 257595825195312500 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q455 := HeckeWeil.Money.payLeft _ _ _ q286 _ (HeckeWeil.Money.payLeft _ _ _ q285 _ q454)
      have q456 := HeckeWeil.Money.payLeft _ _ _ q298 _ (HeckeWeil.Money.payRight _ _ _ q303 _ q455)
      have q457 := HeckeWeil.Money.payScale 39672851562500 6493 q452 q304 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q456
      have q463 := fun (q252 : q59 = q60) (q253 : q254 = q52) (q255 : q258 = HeckeWeil.Money.scale 650 q259) (q260 : HeckeWeil.Money.scale 1 q261 = HeckeWeil.Money.scale 100000000000000000000 q8) (q262 : q263 = q261)
        (q264 : q265 = HeckeWeil.Money.scale 20000000000 q8) (q266 : Real.log (HeckeWeil.Money.NormLemma.qp 14 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
        (q267 : q269 = q270 + q258) (q271 : q259 = Real.log (HeckeWeil.Money.NormLemma.qp 14 0) + q272) (q273 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
        (q274 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q275 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511
        (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q276 : q254 < q269) (q277 : q270 ≤ q263) (q278 : q272 ≤ q265) (q279 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0))) => have q308 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q305 q307 (HeckeWeil.Money.flipEq _ _ q252) :); have q316 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q298 _ q309)
        (HeckeWeil.Money.payLeft _ _ _ q298 _ q315) (HeckeWeil.Money.flipEq _ _ q253) :); have q330 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q321 _ q317) q329 (@HeckeWeil.Money.weakenEq q258 _ q255) :);
        have q339 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q334 q338 (@HeckeWeil.Money.weakenEq _ _ q260) :); have q340 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q308 q316) (HeckeWeil.Money.stepLL _ _ _ q330 q339) :);
        have q346 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q342 q345 (HeckeWeil.Money.weakenEq _ _ q262) :); have q358 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q349 q357 (HeckeWeil.Money.weakenEq _ _ q264) :);
        have q371 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q361 q370 (@HeckeWeil.Money.weakenEq _ _ q266) :); have q383 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q365 _ q374) q382
        (@HeckeWeil.Money.weakenEq q269 _ q267) :); have q384 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q346 q358) (HeckeWeil.Money.stepLL _ _ _ q371 q383) :); have q393 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payLeft _ _ _ q388 _ q387) q392 (@HeckeWeil.Money.weakenEq q259 _ q271) :); have q404 := (HeckeWeil.Money.stepLT _ _ _ q393 (HeckeWeil.Money.payLt _ _ _ _ _ _ q400 q403 q273) :);
        have q424 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q410 q414 q274) (HeckeWeil.Money.payLe _ _ _ _ _ _ q419 q423 q275) :); have q429 := (HeckeWeil.Money.payLt _ _ _ _ _ _
        (HeckeWeil.Money.payLeft _ _ _ q417 _ q426) q428 q276 :); have q434 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q430 (HeckeWeil.Money.payRight _ _ _ q427 _ q433) q277 :); have q441 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q427 _ q437) q440 q278 :); have q462 := (fun (q280 : HeckeWeil.Money.scale 16384 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < q52) => have q458 := (HeckeWeil.Money.stepTL _ _ _
        (HeckeWeil.Money.payLt _ _ _ _ _ _ q447 q449 q280) (HeckeWeil.Money.payLe _ _ _ _ _ _ q453 q457 q279) :); have q459 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q429 q434)
        (HeckeWeil.Money.stepLT _ _ _ q441 q458) :); have q460 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q404 q424) q459 :); have q461 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q340 q384) q460 :);
        (HeckeWeil.Money.crash _ q461 :) :); (HeckeWeil.Money.refuteLt _ _ q462 :)
      have q464 := HeckeWeil.Money.DB.mulScale 99999999999999999999999 0 q8
      have q465 := HeckeWeil.Money.DB.mulScale 99999999999999999999 0 q8
      have q466 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 14) (HeckeWeil.Money.NormLemma.rr q3)
      have q467 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q466 (HeckeWeil.Money.NormLemma.qp_nat 649)
      have q468 := HeckeWeil.Money.NormLemma.tr _ _ _ q467 (HeckeWeil.Money.NormLemma.rpnat q256 649)
      have q469 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (15 * q3) 650) q468
      have q470 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q469 (HeckeWeil.Money.NormLemma.rr q4)
      have q471 := HeckeWeil.Money.NormLemma.tr _ _ _ q470 (HeckeWeil.Money.NormLemma.ticomm q257 q4)
      have q472 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 20)
      have q473 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 20
      have q474 := HeckeWeil.Money.NormLemma.qp_pow 9 0 21 999999999999999999999 0 rfl
      have q475 := HeckeWeil.Money.NormLemma.tr _ _ _ q472 (HeckeWeil.Money.NormLemma.tr _ _ _ q473 q474)
      have q476 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 21) q475
      have q477 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q476
      have q478 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)
      have q479 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 21) (HeckeWeil.Money.NormLemma.tr _ _ _ q477 q478)
      have q480 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q479 (HeckeWeil.Money.NormLemma.rr 1)
      have q481 := HeckeWeil.Money.NormLemma.ti1 (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)
      have q482 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) (HeckeWeil.Money.NormLemma.qp_nat 99)
      have q483 := HeckeWeil.Money.NormLemma.ticomm q8 (HeckeWeil.Money.NormLemma.qp 99 0)
      have q484 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q480 q481) (HeckeWeil.Money.NormLemma.tr _ _ _ q482 q483)
      have q485 := HeckeWeil.Money.NormLemma.tr _ _ _ q484 (@HeckeWeil.Money.NormLemma.tr _ _ q52 (@HeckeWeil.Money.NormLemma.tiass' _ _ q8) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q8 q8
        (@HeckeWeil.Money.NormLemma.qp_mul 999999999999999999999 0 99 0 99999999999999999999999 0 rfl) (HeckeWeil.Money.NormLemma.rr q8)))
      have q486 := HeckeWeil.Money.Translate.r_le _ (sharp u 1) _ _ q471 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q485)
      have q494 := fun (q489 : 0 < q257) (q490 : 0 ≤ q256) => have q493 := (fun (q491 : q256 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 649 q490 q491) q489 :); (HeckeWeil.Money.refuteLe _ _ q493 :)
      have q500 := fun (q495 : 0 < q268) (q496 : 0 ≤ q4) => have q499 := (fun (q497 : q257 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q496 q497) q495 :); (HeckeWeil.Money.refuteLe _ _ q499 :)
      have q501 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q4)
      have q502 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q3)
      have q503 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 14 0 q3) q502
      have q505 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
      have q511 := fun (q506 : 0 < q268) (q507 : 0 ≤ q257) => have q510 := (fun (q508 : q4 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q508 q507) q506 :); (HeckeWeil.Money.refuteLe _ _ q510 :)
      have q513 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 17)
      have q514 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 17
      have q515 := HeckeWeil.Money.NormLemma.qp_pow 9 0 18 999999999999999999 0 rfl
      have q516 := HeckeWeil.Money.NormLemma.tr _ _ _ q513 (HeckeWeil.Money.NormLemma.tr _ _ _ q514 q515)
      have q517 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 18) q516
      have q518 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q517
      have q519 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999999999999999 0)
      have q520 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 18) (HeckeWeil.Money.NormLemma.tr _ _ _ q518 q519)
      have q521 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q520 (HeckeWeil.Money.NormLemma.tr _ _ _ q482 q483)
      have q522 := HeckeWeil.Money.NormLemma.tr _ _ _ q521 (@HeckeWeil.Money.NormLemma.tr _ _ q261 (@HeckeWeil.Money.NormLemma.tiass' _ _ q8) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q8 q8
        (@HeckeWeil.Money.NormLemma.qp_mul 999999999999999999 0 99 0 99999999999999999999 0 rfl) (HeckeWeil.Money.NormLemma.rr q8)))
      have q523 := HeckeWeil.Money.Translate.r_le _ (mMax u) _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.co Real.exp _ _ q522)
      have q524 := HeckeWeil.Money.Translate.yes _ _ q523 (@m_bound E u c)
      have q525 := HeckeWeil.Money.stepTL _ _ _ q42 (HeckeWeil.Money.flipEq _ _ q47)
      have q526 := HeckeWeil.Money.Translate.rpowN (Param.X u) (100 * Param.B)
      have q527 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 100 * Nat.cast 200000000) _ (HeckeWeil.Money.Translate.nmul 100 Param.B) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
        (HeckeWeil.Money.NormLemma.qp_nat 99) (@HeckeWeil.Money.NormLemma.qp_nat 199999999)) (@HeckeWeil.Money.NormLemma.qp_mul 99 0 199999999 0 19999999999 0 rfl))
      have q528 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) q527
      have q529 := HeckeWeil.Money.NormLemma.tr _ _ _ q528 (HeckeWeil.Money.NormLemma.rpnat q7 19999999999)
      have q530 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q7 (Nat.cast (OfNat.ofNat (nat_lit 100) * Param.B))) _ q526 q529
      have q531 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q530
      have q532 := HeckeWeil.Money.Translate.yes _ _ q531 (Param.D_real u)
      have q533 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 20000000000 q525) (HeckeWeil.Money.flipEq _ _ q532)
      have q534 := HeckeWeil.Money.DB.logPosLe _ _ q533 (HeckeWeil.Money.weakenEq _ _ q532)
      have q535 := HeckeWeil.Money.LogConst.powBound 2 1 4096 6493 rfl
      have q537 := HeckeWeil.Money.DB.logPosLe _ _ q525 (HeckeWeil.Money.weakenEq _ _ q47)
      have q538 := HeckeWeil.Money.LogConst.powBound 1 4 9510 4096 rfl
      have q539 := HeckeWeil.Money.LogConst.splitLog 8388607 1 23 0 rfl
      have q540 := HeckeWeil.Money.LogConst.splitLog 99999999999999999999999 4 23 8388607 rfl
      have q541 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
      have q544 := fun (q1 : ¬(15 * q3) ^ 650 * q4 ≤ sharp u 1) => have q487 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q486 q1) :); have q488 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.relax _ _
        (@Real.exp_pos q52)) q487 :); have q504 := (HeckeWeil.Money.protectCut _ q494 (HeckeWeil.Money.protectCut _ q500 q488 q501) q503 :); have q512 := (HeckeWeil.Money.protectCut _ q511 q488 (HeckeWeil.Money.DB.evenNN q256 325) :);
        have q536 := (HeckeWeil.Money.protectCut _ q463 q464 (Real.log_exp q52) (HeckeWeil.Money.DB.powLog q256 650) q465 (Real.log_exp q261) (HeckeWeil.Money.DB.powLog q7 20000000000) (HeckeWeil.Money.LogConst.splitLog 14 4 1 2 rfl)
        (HeckeWeil.Money.DB.mulLogP _ _ q488) (HeckeWeil.Money.DB.mulLogP _ _ q504) HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper q505 (@HeckeWeil.Money.DB.logPosLt _ q268 (@Real.exp_pos q52) q487)
        (HeckeWeil.Money.DB.logPosLe _ _ q512 q524) q534 q535 :); have q542 := (HeckeWeil.Money.protectCut _ q224 (HeckeWeil.Money.protectCut _ q251) q536 q49 q537 (HeckeWeil.Money.DB.rpLog _ _ _ q40 q41) (@HeckeWeil.Money.DB.logPosLe _ q5
        (@Real.exp_pos _) q25) q538 q539 q540 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q541 q464 :); (HeckeWeil.Money.badPair _ _ q50 (HeckeWeil.Money.protectCut _ q57 q542) :)
      exact q0 (byContradiction q544)); intro hb)
  apply (pow_le_pow_left₀ (by positivity) hb _).trans
  rw [sharp, sharp, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_sub (Fin.le_def.mp h)]
  exact le_of_eq (by congr 1; ring)

lemma arch_coarse (hd : d ∣ u.D) (hj : Dyad j) (hp : P ∈ grid u.D)
    (e : AutC) (x y : Leaf d j k) :
    ‖e (((reference A hd).packet hj).test P c.m k x y)‖ ≤ sharp u (j+k) :=
  (c.arch_bound A hd hj hp e x y).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 : ℝ := Nat.cast y.2.val
                                     let q3 := Nat.cast j + q2
                                     let q4 : ℝ := Nat.cast x.2.val
                                     let q5 : ℝ := Nat.cast j + Nat.cast k
                                     have q6 := HeckeWeil.Money.payLeaf 0 1000000000000000000000 (Nat.cast j)
                                     let q7 := HeckeWeil.Money.scale 1000000000000000000000 q2
                                     let q8 := HeckeWeil.Money.scale 1000000000000000000000 q3
                                     let q9 := -q4
                                     let q10 := HeckeWeil.Money.scale 1000000000000000000000 q9
                                     let q11 := HeckeWeil.Money.scale 1000000000000000000000 q4 + q10
                                     let q12 := q8 + q11
                                     have q13 := HeckeWeil.Money.payLeft _ _ _ q12 _ (HeckeWeil.Money.payLeft _ _ _ q7 _ q6)
                                     let q14 := q3 + q9
                                     let q15 := HeckeWeil.Money.scale 1000000000000000000000 q14
                                     let q16 := HeckeWeil.Money.NormLemma.qp 999999999999999999999 0 * q14
                                     let q17 := HeckeWeil.Money.scale 1 q16
                                     let q18 := q15 + q17
                                     let q19 := HeckeWeil.Money.scale 1000000000000000000000 q5
                                     let q20 := HeckeWeil.Money.NormLemma.qp 999999999999999999999 0 * q5
                                     let q21 := HeckeWeil.Money.scale 1 q20
                                     let q22 := q19 + q21
                                     let q23 := HeckeWeil.Money.scale 0 (Nat.cast k) + q22
                                     let q24 := q18 + q23
                                     have q25 := HeckeWeil.Money.payLeaf 0 1000000000000000000000 (Nat.cast k)
                                     have q26 := HeckeWeil.Money.payRight 1000000000000000000000 q23 (HeckeWeil.Money.scale 1000000000000000000000 (Nat.cast k) + q22) q18 (Nat.cast k) (HeckeWeil.Money.payLeft _ _ _ q22 _ q25)
                                     let q27 := HeckeWeil.Money.scale 1000000000000000000000 (Nat.cast j)
                                     have q28 := HeckeWeil.Money.payRight _ _ _ (q27 + q7 + q12) _ q26
                                     have q29 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q24 _ q13) q28
                                     have q30 := HeckeWeil.Money.payLeaf 1000000000000000000000 1000000000000000000000 q5
                                     have q31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Nat.cast k)) _ (HeckeWeil.Money.payLeft _ _ _ q21 _ q30)
                                     let q32 := HeckeWeil.Money.scale 0 (Nat.cast j) + q7
                                     let q33 := q32 + q12
                                     have q34 := HeckeWeil.Money.payRight _ _ _ q33 _ (HeckeWeil.Money.payRight _ _ _ q18 _ q31)
                                     have q35 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q5)
                                     have q36 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Nat.cast k)) _ (@HeckeWeil.Money.payRight 1 q21 _ q19 q20 (@HeckeWeil.Money.payLeaf 1 1 q20))
                                     have q37 := HeckeWeil.Money.payRight _ _ _ q33 _ (HeckeWeil.Money.payRight _ _ _ q18 _ q36)
                                     let q38 := HeckeWeil.Money.scale 0 (Nat.cast k) + (q19 + HeckeWeil.Money.scale 2 q20)
                                     let q39 := q18 + q38
                                     have q40 := HeckeWeil.Money.payScale 1 1 (q33 + q24) (q33 + q39) q20 q37
                                     have q41 := HeckeWeil.Money.DB.mulScale 999999999999999999999 0 q5
                                     have q42 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 1000000000000000000000 _ _ q5 q34) q40 (HeckeWeil.Money.flipEq _ _ q41)
                                     have q43 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q29 q34 q35) q42
                                     have q44 := HeckeWeil.Money.payLeaf 0 1000000000000000000000 q3
                                     have q45 := HeckeWeil.Money.payRight _ _ _ q32 _ (HeckeWeil.Money.payLeft _ _ _ q11 _ q44)
                                     have q46 := HeckeWeil.Money.payLeaf 1000000000000000000000 1000000000000000000000 q2
                                     let q47 := HeckeWeil.Money.scale 0 q3
                                     have q48 := HeckeWeil.Money.payLeft _ _ _ (q47 + q11) _ (HeckeWeil.Money.payRight _ _ _ q27 _ q46)
                                     have q49 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1000000000000000000000 _ _ q39 _ (@HeckeWeil.Money.payLeft 1000000000000000000000 q32 _ _ _
                                       (HeckeWeil.Money.payLeft _ _ _ q7 _ q6))) (HeckeWeil.Money.payLeft _ _ _ q39 _ q48)
                                     have q50 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q3)
                                     have q51 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q39 _ q45) q49 q50
                                     have q52 := HeckeWeil.Money.payLeaf 0 1000000000000000000000 q9
                                     have q53 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1000000000000000000000 q4) _ q52
                                     let q54 := q27 + HeckeWeil.Money.scale 2000000000000000000000 q2
                                     have q55 := HeckeWeil.Money.payRight _ _ _ q54 _ (HeckeWeil.Money.payRight _ _ _ q47 _ q53)
                                     have q56 := HeckeWeil.Money.payLeaf 0 1000000000000000000000 q4
                                     have q57 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q9) _ q56
                                     have q58 := HeckeWeil.Money.payRight _ _ _ q54 _ (HeckeWeil.Money.payRight _ _ _ q47 _ q57)
                                     have q59 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q39 _ q58)
                                     have q60 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q9)
                                     have q61 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q39 _ q55) q59 q60
                                     have q62 := HeckeWeil.Money.stepLL _ _ _ q43 (HeckeWeil.Money.stepLL _ _ _ q51 q61)
                                     let q63 := HeckeWeil.Money.scale 0 q4
                                     have q64 := HeckeWeil.Money.payRight _ _ _ (q54 + (q47 + (q63 + HeckeWeil.Money.scale 0 q9))) _ (@HeckeWeil.Money.payLeft 1000000000000000000000 _ q18 q38 q14
                                       (@HeckeWeil.Money.payLeft 1000000000000000000000 _ q15 q17 q14 (@HeckeWeil.Money.payLeaf 0 1000000000000000000000 q14)))
                                     have q65 := HeckeWeil.Money.payRight _ _ _ q8 _ (HeckeWeil.Money.payRight _ _ _ q63 _ q52)
                                     let q66 := HeckeWeil.Money.scale 0 q14
                                     let q67 := q66 + q17 + q38
                                     have q68 := HeckeWeil.Money.payLeft _ _ _ q67 _ (HeckeWeil.Money.payRight _ _ _ q54 _ q65)
                                     have q69 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1000000000000000000000 _ _ _ q3 (@HeckeWeil.Money.payRight 1000000000000000000000 _ _ q54 q3
                                       (@HeckeWeil.Money.payLeft 1000000000000000000000 q47 q8 _ q3 q44))) q68
                                     have q70 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q14)
                                     let q71 := q54 + (q8 + (q63 + q10))
                                     have q72 := HeckeWeil.Money.payRight _ _ _ q71 _ (@HeckeWeil.Money.payLeft 1 _ _ q38 q16 (@HeckeWeil.Money.payRight 1 _ q17 q66 q16 (@HeckeWeil.Money.payLeaf 0 1 q16)))
                                     let q73 := HeckeWeil.Money.scale 0 q16
                                     let q74 := q71 + (q66 + q73 + q38)
                                     have q75 := HeckeWeil.Money.payScale 1 1 q74 (q71 + q67) q16 q72
                                     have q76 := HeckeWeil.Money.payRight _ _ _ q71 _ (@HeckeWeil.Money.payLeft 1000000000000000000000 _ _ q38 q14 (@HeckeWeil.Money.payLeft 1000000000000000000000 q66 q15 q73 q14
                                       (@HeckeWeil.Money.payLeaf 0 1000000000000000000000 q14)))
                                     let q77 := q15 + q73
                                     let q78 := q77 + q38
                                     have q79 := HeckeWeil.Money.payScale 1 1000000000000000000000 q74 (q71 + q78) q14 q76
                                     have q80 := HeckeWeil.Money.DB.mulScale 999999999999999999999 0 q14
                                     have q81 := HeckeWeil.Money.payLe _ _ _ _ _ _ q75 q79 (HeckeWeil.Money.weakenEq _ _ q80)
                                     have q82 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q64 q69 q70) q81
                                     have q83 := HeckeWeil.Money.payLeft _ _ _ q78 _ (@HeckeWeil.Money.payRight 1000000000000000000000 _ q12 q54 q4 (@HeckeWeil.Money.payRight 1000000000000000000000 _ q11 q8 q4
                                       (@HeckeWeil.Money.payLeft 1000000000000000000000 q63 _ q10 q4 q56)))
                                     have q84 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q4)
                                     have q85 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1000000000000000000000 _) q83 q84
                                     have q86 := HeckeWeil.Money.payRight _ _ _ q15 _ (HeckeWeil.Money.payLeaf 0 1 q16)
                                     let q87 := q54 + q12
                                     have q88 := HeckeWeil.Money.payRight 1 (q77 + q23) q24 q87 q16 (HeckeWeil.Money.payLeft _ _ _ q23 _ q86)
                                     have q89 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                     have q90 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 20)
                                     have q91 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 20
                                     have q92 := HeckeWeil.Money.NormLemma.qp_pow 9 0 21 999999999999999999999 0 rfl
                                     have q93 := HeckeWeil.Money.NormLemma.tr _ _ _ q90 (HeckeWeil.Money.NormLemma.tr _ _ _ q91 q92)
                                     have q94 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 21) q93
                                     have q95 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q94
                                     have q96 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 999999999999999999999 0)
                                     have q97 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 21) (HeckeWeil.Money.NormLemma.tr _ _ _ q95 q96)
                                     have q98 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q97 (HeckeWeil.Money.Translate.rsub q3 q4)
                                     have q99 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q97 (HeckeWeil.Money.NormLemma.rr q5)
                                     have q102 := HeckeWeil.Money.Translate.n_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.rr (Nat.cast k))
                                     have q103 := HeckeWeil.Money.Translate.yes _ _ q102 (@Fin.isLt k y.2)
                                     have q104 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1000000000000000000000 _ q87 q24 q2 (@HeckeWeil.Money.payLeft 1000000000000000000000 _ q54 q12 q2
                                       (HeckeWeil.Money.payRight _ _ _ q27 _ q46))) q28 q103
                                     have q107 := fun (q1 : ¬OfScientific.ofScientific 1 false 21 * (q3 - q4) ≤ OfScientific.ofScientific 1 false 21 * q5) => have q100 := (HeckeWeil.Money.Translate.no _ _
                                       (HeckeWeil.Money.Translate.r_le _ _ _ _ q98 q99) q1 :); have q101 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q78 _ q20 (@HeckeWeil.Money.payRight 1 q23 q38 q77 q20 q36)) q88
                                       (HeckeWeil.Money.refuteLe _ _ q100) :); have q105 := (HeckeWeil.Money.stepLT _ _ _ q85 (HeckeWeil.Money.stepTT _ _ _ q101 q104) :); have q106 := (HeckeWeil.Money.stepLT _ _ _ q62
                                       (HeckeWeil.Money.stepLT _ _ _ q82 q105) :); (HeckeWeil.Money.crash _ q106 :)
                                     exact byContradiction q107)) u.L_pos.le))

lemma fin_bound (hd : d ∣ u.D) (hj : Dyad j) (hp : P ∈ grid u.D)
    {p : Nat.Primes} (e : ℂ ≃+* Cp p) (x y : Leaf d j k) :
    ‖e (((reference A hd).packet hj).test P c.m k x y)‖ ≤ 1 := by
  obtain ⟨M,h,hM⟩ := c.finite_budget A hd hj hp e
  exact (Packet.test_entry h c.m x y).trans (pow_le_one₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                              have q2 := Tropic.Step.pow_even Mist.kit M (Tropic.Op.pow Mist.kit M 650) 325 rfl
                                                              have q3 := @Eq.refl ℝ (Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit M 650) (DFunLike.coe (World.v (World.fin e)) (Nat.cast c.m)))
                                                              have q4 := @Mist.Abs.basic ℂ Complex.instField (World.v (World.fin e)) (Nat.cast c.m)
                                                              have q5 := Tropic.Step.prod_sign _ _ _ _ q3 false false q2 (And.left q4)
                                                              have q6 := fun (q1 : (¬0 ≤ M ^ 650 * DFunLike.coe (World.v (World.fin e)) (Nat.cast c.m) :)) => q1 q5
                                                              exact byContradiction q6)) hM)

end Caliber
end OAI.NumberTheory.ShaFiniteness.Jets
