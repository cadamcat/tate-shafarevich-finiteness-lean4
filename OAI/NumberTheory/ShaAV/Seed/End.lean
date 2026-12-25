-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Pay
public import OAI.NumberTheory.ShaAV.Seed.Extract
public import OAI.NumberTheory.ShaAV.Seed.Prelim
public import OAI.NumberTheory.ShaAV.Seed.SpanAPI

/-!
# End of point construction

Apply the high-period small-section spanning lemma for switches.
Both requests now follow from the origin, division and marked-root stages.
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness

variable [NNData] [Span.API] [MetricKit]
variable {X : AV} [X.Algebraic] [X.Standard] [X.Simple] {F : Amb} [NumberField F]

theorem make (hg : 0 < X.g) (d : X.Defined F) (S : Finset Nat.Primes) (hs : Safe X S) :
    ∀ᶠ u in largeV X.g, Origins d S u → (∀ p ∉ S, CanDivide d S u p) → Roots d S u →
      ∀ p M (T : Twist (X.auto d)), Input S u p M T → Output S u p T := by
  obtain ⟨A, -, plain⟩ := Span.PlainAPI.plain X
  obtain ⟨c, -, switches⟩ := Span.API.for_switch X hg F d
  filter_upwards [ParamV.eventually_dim, eventual_nat X.g X.e,
    eventual_real X.g A, eventual_nat X.g c] with u hd he ha hc
  intro origins div roots p M T h
  obtain ⟨K, nK, a, z⟩ := origins p M T h
  obtain ⟨good, unit⟩ := hs p h.clean
  refine z.output roots (div p h.clean) hd h.low h.high good (unit u) ?_ ?_
  · exact span_paid _ (plain K (d.mono z.le) _).symm.le ha he h.high (Nat.sub_le ..)
  · intro τ ht
    have sp := switches T z.le z.defined z.alg (z.height.trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 : ℝ := Nat.cast (ParamV.D u)
                                                                    let q3 := q2 ^ 2
                                                                    let q4 := OAI.NumberTheory.HeckeWeil.Money.scale 3 (Real.log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q3)
                                                                    let q5 := q3⁻¹
                                                                    have q6 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q4 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q2) + OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                                      (Real.log q5))) (q4 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log q2) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q5))) (Real.log q2)
                                                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 _)))
                                                                    have q7 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q2 2)
                                                                    have q8 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q4 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
                                                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q7
                                                                    have q9 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log q3)
                                                                    have q10 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3 (Real.log 1)) _ q9
                                                                    have q11 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q2) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                                                                      (Real.log q5)) _ q10
                                                                    have q12 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q11
                                                                    have q13 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (Real.log_inv q3)
                                                                    have q14 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
                                                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _))) q12 q13
                                                                    have q15 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q8 q14
                                                                    have q16 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ Real.log_one
                                                                    have q17 := OAI.NumberTheory.HeckeWeil.Money.payZero 3 (q4 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q2) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                                                                      (Real.log q5)))
                                                                    have q18 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 3 (Real.log 1)
                                                                    have q19 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q3)) _ q18
                                                                    have q20 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q2) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                                                                      (Real.log q5)) _ q19
                                                                    have q21 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q17 q20 q16
                                                                    have q22 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q2 2
                                                                    have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                                                                    have q24 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q23
                                                                    have q25 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q2 1
                                                                    have q26 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q24 q25
                                                                    have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q22 q26
                                                                    have q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q27
                                                                    have q29 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q28 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1)
                                                                    have q33 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5 1 (Real.log 1)
                                                                    have q34 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q3)) _ q33
                                                                    have q35 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q2) + OAI.NumberTheory.HeckeWeil.Money.scale 0
                                                                      (Real.log q5)) _ q34
                                                                    have q36 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (Real.log q5)
                                                                    have q37 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q2)) _ q36
                                                                    have q38 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5 (Real.log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                                      (Real.log q3)) _ q37
                                                                    have q40 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                                                    have q48 := fun (q41 : 0 < q3) (q42 : 0 ≤ q2) => have q46 := (fun (q43 : q2 ≤ 0) => have q44 := (OAI.NumberTheory.HeckeWeil.Money.DB.powZero _ 1 q42 q43 :);
                                                                      (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q44 q41 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q46 :)
                                                                    have q55 := fun (q49 : 0 < q5) => have q53 := (fun (q50 : q3 ≤ 0) => have q51 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np
                                                                      (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q3) q50 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q51 q49 :) :);
                                                                      (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q53 :)
                                                                    have q56 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos
                                                                    have q59 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                                                    have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 2 (Real.log 1)
                                                                    have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q3)) _ q63
                                                                    have q65 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q2) + OAI.NumberTheory.HeckeWeil.Money.scale 1
                                                                      (Real.log q5)) _ q64
                                                                    have q66 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 (Real.log q2)
                                                                    have q67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q5)) _ q66
                                                                    have q68 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q4 _ q67
                                                                    have q73 := fun (q1 : (¬(q2 ^ 2)⁻¹ ≤ 1 :)) => have q30 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q29 q1 :);
                                                                      have q31 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q30 :);
                                                                      have q32 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q31 :);
                                                                      have q39 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q35 q38 q32 :); have q57 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q56 q31 :);
                                                                      have q58 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q55 q57 :); have q60 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q48 q58 q59 :);
                                                                      have q61 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q40 q60 :); have q62 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                                      (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) OAI.NumberTheory.HeckeWeil.Money.DB.onePos q61 :);
                                                                      have q69 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q65 q68 q62 :); have q70 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q39 q69 :);
                                                                      have q71 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q21 q70 :); have q72 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q15 q71 :);
                                                                      (OAI.NumberTheory.HeckeWeil.Money.crash _ q72 :)
                                                                    exact Classical.byContradiction q73)))
      (z.grid _ ht) u.D_pos ht (start_cost z.budget) (hc.trans (p_large h.low))
      (ordSw_pos u) (hc.trans (by (set_option backward.isDefEq.respectTransparency false in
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
                                     (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400 (Real.log
                                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q62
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
                                     (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400 (Real.log
                                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q72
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
                                     (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867148800 (Real.log
                                     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q94
                                   have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ q95
                                   have q97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q96
                                   have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q78 _ q97
                                   have q108 := fun (q99 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                     (q100 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                     have q102 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q99 :); have q103 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q100 :); have q106 := (fun (q101 : Real.log
                                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q104 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q103 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q101) :);
                                     have q105 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q102 q104 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q105 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q106 :)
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
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q153 :); have q157 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q154 :); have q160 := (fun (q155 : 1 ≤ Real.log
                                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q158 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q157 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q155) :); have q159 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q156 q158 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q159 :) :);
                                     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q160 :)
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
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q8)) q184 q182) :); have q190 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q188 q189 :);
                                     (OAI.NumberTheory.HeckeWeil.Money.crash _ q190 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q191 :)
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
                                   have q213 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 6 (q212 + q207) (q167 + q207) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q211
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
                                     have q246 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q238 q245 :); have q247 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q244 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q8
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q233 q228 _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q8))) q230 :); have q252 := (fun (q232 : q218 ≤ 0) =>
                                     have q248 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q234 q218 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q227 _ q228 q218
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q218))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q232 :); have q249 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q234 _ q11 q240) q231) q248 :);
                                     have q250 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q247 q249 :); have q251 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q246 q250 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q251 :) :);
                                     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q252 :)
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
                                   have q271 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q266 + q268) q270 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q233 q228 _ q8
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q8)))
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
                                     have q282 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q280 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q266 _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q233 _ q265 q8
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q8))) q261 :); have q283 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q281 q282 :);
                                     have q284 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q276 q283 :); have q290 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q287 q289 q262 :);
                                     have q295 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q291 q294 q263 :); have q304 := (fun (q264 : q6 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q8) =>
                                     have q300 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q285 _ q268 q6 q288) q299 q264 :);
                                     have q301 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q295 q300 :); have q302 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q290 q301 :);
                                     have q303 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q284 q302 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q303 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q304 :)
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
                                     have q340 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q337 q339 q332 :); have q342 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q337 q334 :); have q345 := (fun (q335 : q16 < Real.exp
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
                                   have q371 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q347 q370 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q333 _ q333 q118 q348)
                                     (@ParamV.y_big u))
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
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 22644838727961076115789882675683365521404723200 _ _ q376 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 22644838727961076115789882675683365521404723200 _)))
                                   let q383 := q135 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q376) + q329
                                   have q384 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 128 q383 (q135 + q377 + q329) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q382
                                   have q385 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q384
                                   have q386 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q381 q385
                                   let q387 := q328 + q206
                                   have q388 := OAI.NumberTheory.HeckeWeil.Money.payScale 519900 340282366920938463463374607431768211456 (q378 + q387) q383 (Real.log q6 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (Real.log
                                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q386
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
                                     have q404 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q402 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q266 _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q233 _ q265 q8
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q8))) q391 :); have q405 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q403 q404 :);
                                     have q406 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q398 q405 :); have q413 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q410 q412 q392 :);
                                     have q418 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q414 q417 q393 :); have q427 := (fun (q394 : q6 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q8) =>
                                     have q423 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q407 _ q395 q6 q411) q422 q394 :);
                                     have q424 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q418 q423 :); have q425 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q413 q424 :);
                                     have q426 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q406 q425 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q426 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q427 :)
                                   have q430 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q429 q307 q196 q202 q315 q122
                                   have q431 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q8) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q8 _
                                     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q8) 5) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q6) q257 q430
                                   have q432 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q6) 128 q431
                                   have q433 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q388 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 519900 q378 _ q387 q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 519900 _ q27 q377 q6
                                     (@OAI.NumberTheory.HeckeWeil.Money.payRight 519900 q48 q21 _ q6 q43))) q432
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
                                     (q27 + (OAI.NumberTheory.HeckeWeil.Money.scale 22644838727961076115789882675683365521404723200 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q441) + q387) (q445 + q387) (Real.log
                                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q444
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
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) q451 :); have q455 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) q452 :); have q461 := (fun (q453 : OAI.NumberTheory.HeckeWeil.Money.scale 2
                                     (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q458 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _
                                     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) q457 q453 :);
                                     have q459 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q455 q458 :); have q460 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q454 q459 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q460 :) :);
                                     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q461 :)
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
                                     (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400 (Real.log
                                     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q469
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
                                   have q492 := fun (q476 : (Nat.cast (ell u) = ParamV.P u ^ 300 :)) (q477 : q333 ≤ q16) (q478 : Nat.cast (ell u) < q333) => have q486 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q482 q485
                                     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q476) :); have q487 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q486 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q333 q16
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q333 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q333 q336)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q16
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q16 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q16))) q477) :); have q490 := (fun (q479 : (q16 < ParamV.P u ^ 300 :)) =>
                                     have q488 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q16 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q16
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q16 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q16))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ q481) q479)
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q333 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ q483))
                                     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q333 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q333 q336)) q478) :); have q489 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q487 q488 :);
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
                                   exact Classical.byContradiction q512))) (by rw [← hd]; exact cost_bound h.high)
      (h.high.trans (by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q3 : ℝ := Nat.cast u.base.t
                         let q4 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q3
                         let q5 := OAI.NumberTheory.HeckeWeil.Money.scale 254361069273401501438872519055246738063359999999999999999999999999999999999999999999999999999999997821397441673316140176056874291811688487321426700 q4
                         let q6 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * ParamV.P u
                         let q7 := Real.log q6
                         let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 q7
                         let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + q8
                         let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 (Real.log
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q5 + q9
                         let q11 := Real.log (ParamV.P u)
                         let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999978141111454916215453271473655101789516595200000 q11
                         let q13 : ℝ := Nat.cast (Param.r u.base)
                         let q14 := Real.log q13
                         have q15 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 254361069273401501438872519055246738063359999999999999999999999999999999999999999999999999999999997821397441673316140176056874291811688487321426700 q14
                         have q16 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q15
                         have q17 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q12 _ q16
                         have q18 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q10 _ q17
                         let q19 := Real.log (q13 ^ 100)
                         let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 2543610692734015014388725190552467380633599999999999999999999999999999999999999999999999999999999978213974416733161401760568742918116884873214267 q19
                         let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log q11)
                         let q22 := q20 + q21
                         let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log q14)
                         let q24 := Real.log (ParamV.P u ^ 300)
                         let q25 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 q24
                         let q26 := q23 + q25
                         let q27 := q22 + q26
                         let q28 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q3)
                         let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 254361069273401501438872519055246738063359999999999999999999999999999999999999999999999999999999997821397441673316140176056874291811688487321426700 q28
                         let q30 := q29 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                         let q31 := Real.log q4
                         let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q31
                         let q33 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log q3)
                         let q34 := q33 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.exp
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                         let q35 := q32 + q34
                         let q36 := q30 + q35
                         let q37 := q27 + q36
                         have q38 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q37 _ q18
                         let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q14
                         let q40 := q39 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                         let q41 := q12 + q40 + q10
                         let q42 := OAI.NumberTheory.HeckeWeil.Money.scale 254361069273401501438872519055246738063359999999999999999999999999999999999999999999999999999999997821397441673316140176056874291811688487321426700 q14 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                         let q43 := q12 + q42
                         let q44 := q43 + q10
                         have q45 := OAI.NumberTheory.HeckeWeil.Money.payScale 2543610692734015014388725190552467380633599999999999999999999999999999999999999999999999999999999978213974416733161401760568742918116884873214267 100 (q41 + q37)
                           (q44 + q37) q14 q38
                         have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q36 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2543610692734015014388725190552467380633599999999999999999999999999999999999999999999999999999999978213974416733161401760568742918116884873214267 q22 _ q26 q19
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2543610692734015014388725190552467380633599999999999999999999999999999999999999999999999999999999978213974416733161401760568742918116884873214267 q20 _ q21 q19
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2543610692734015014388725190552467380633599999999999999999999999999999999999999999999999999999999978213974416733161401760568742918116884873214267 2543610692734015014388725190552467380633599999999999999999999999999999999999999999999999999999999978213974416733161401760568742918116884873214267 q19)))
                         have q47 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _ q46
                         have q48 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q13 100
                         have q49 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q45 q47 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q48)
                         have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q10 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999978141111454916215453271473655101789516595200000 _ q12 q40 q11
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999978141111454916215453271473655101789516595200000 _ _ _ q11
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999978141111454916215453271473655101789516595200000 q11)))
                         let q51 := OAI.NumberTheory.HeckeWeil.Money.scale 5087221385468030028777450381104934761267199999999999999999999999999999999999999999999999999999999956427948833466322803521137485836233769746428534 q19 + q21
                         let q52 := q51 + q26 + q36
                         have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q52 _ q50
                         let q54 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q11 + q40 + q10
                         have q55 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 300 (q54 + q52)
                           (q41 + q52) q11 q53
                         have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q36 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 q26 _ q51 q24
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 q25 _ q23 q24
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 q24)))
                         have q57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q54 _ q56
                         have q58 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 300
                         have q59 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q55 q57 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q58)
                         have q60 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q49 q59
                         have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                         have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q11) _ q61
                         have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q40 _ q62
                         have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q10 _ q63
                         let q65 := q23 + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999854274076366108103021809824367345263443968000 q24
                         let q66 := q51 + q65
                         let q67 := q66 + q36
                         have q68 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q64
                         let q69 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q11
                         let q70 := q69 + q40
                         let q71 := q70 + q10
                         let q72 := q71 + q67
                         have q73 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q72
                           (q54 + q67) 1 q68
                         have q74 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q10 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q40 _ q69 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q39 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                         have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q74
                         have q76 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q72 (q69 + (q39 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q10 + q67)
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q75
                         have q77 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q73 q76 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                         have q78 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q30 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q34 _ q32 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q33 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                         have q79 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q78
                         have q80 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ q79
                         have q81 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q75 q80 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                         have q82 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q77 q81
                         have q83 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q60 q82
                         have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log 1)
                         have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q8 _ q84
                         have q86 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                           (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 (Real.log
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q5) _ q85
                         have q87 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q70 _ q86
                         let q88 := q32 + (q33 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                         let q89 := q66 + (q30 + q88)
                         have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q89 _ q87
                         have q91 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ Real.log_one
                         have q92 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q90 q91
                         let q93 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1) + q8
                         have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 254361069273401501438872519055246738063359999999999999999999999999999999999999999999999999999999997821397441673316140176056874291811688487321426700 q4
                         have q95 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                           (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 (Real.log
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q94
                         have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q93 _ q95
                         have q97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q70 _ q96
                         have q98 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q89 _ q97
                         have q99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 254361069273401501438872519055246738063359999999999999999999999999999999999999999999999999999999997821397441673316140176056874291811688487321426700 q30 _ q88 q28
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 254361069273401501438872519055246738063359999999999999999999999999999999999999999999999999999999997821397441673316140176056874291811688487321426700 q29 _ _ q28
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 254361069273401501438872519055246738063359999999999999999999999999999999999999999999999999999999997821397441673316140176056874291811688487321426700 254361069273401501438872519055246738063359999999999999999999999999999999999999999999999999999999997821397441673316140176056874291811688487321426700 q28)))
                         let q100 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q4
                         have q101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                           (q70 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 (Real.log
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q100 + q93)) _ q99
                         have q102 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                         have q103 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                         have q104 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q102 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q103)
                         have q105 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q98 q101 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q104)
                         have q106 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q92 q105
                         have q107 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 q7
                         have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1)) _ q107
                         have q109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                           (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 (Real.log
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q100) _ q108
                         have q110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q70 _ q109
                         let q111 := OAI.NumberTheory.HeckeWeil.Money.scale 508722138546803002877745038110493476126719999999999999999999999999999999999999999999999999999999995642794883346632280352113748583623376974642853400 q28
                         let q112 := q111 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                         let q113 := q66 + (q112 + q88)
                         have q114 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q113 _ q110
                         let q115 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q7
                         let q116 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1) + q115
                         have q117 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000
                           (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                         have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q100 _ q117
                         have q119 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q118
                         have q120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q70 _ q119
                         have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q113 _ q120
                         let q122 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999930936290809726329455473489675648323802890240 (Real.log
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q100 + q116
                         have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q122 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 q69 _ q40 q11
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 _ _ _ q11
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 q11)))
                         have q124 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q113 _ q123
                         have q125 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q121 q124
                         have q126 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ell u))
                         have q127 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q126
                         have q128 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                         have q129 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
                         have q130 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q128 q129
                         have q131 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q130 q126
                         have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                         have q139 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ q138
                         have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q32 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q3) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                           (Real.log (Real.exp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ q139
                         have q141 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q140
                         let q142 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 q11
                         let q143 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q142 + q40
                         let q144 := q143 + q122
                         have q145 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q144 _ q141
                         have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log q3)
                         have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q146
                         have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q32 _ q147
                         have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q112 _ q148
                         have q150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q149
                         have q151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q144 _ q150
                         have q152 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q145 q151
                         let q153 := q111 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                         have q154 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q31
                         have q155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q3) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log
                           (Real.exp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q154
                         have q156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q153 _ q155
                         have q157 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q156
                         have q158 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q144 _ q157
                         have q168 := fun (q159 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                           (q160 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                           have q162 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q159 :); have q163 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q160 :); have q166 := (fun (q161 : Real.log
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q164 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q163 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q161) :);
                           have q165 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q162 q164 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q165 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q166 :)
                         have q169 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q168 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                         have q170 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                         have q171 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                         have q172 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                         have q173 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                         have q174 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q173 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                         have q175 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q171 q174
                         have q176 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q175 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                         have q177 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q170 q176
                         have q178 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q177
                         have q179 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q178 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
                         have q180 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q179 (Param.t_big u.base)
                         have q181 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q180
                         have q182 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q169 q181
                         have q183 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q182
                         have q184 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q152 q158 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q183)
                         have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999930085584892423983296815053157068903274250240 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                           (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                         have q186 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q100 _ q185
                         have q187 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q186
                         have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q143 _ q187
                         let q189 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q31
                         let q190 := q66 + (q153 + (q189 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q3) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
                         have q191 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q190 _ q188
                         let q192 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999930085584892423983296815053157068903274250240 (Real.log
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q100 + q116
                         let q193 := q143 + q192 + q190
                         have q194 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q193
                           (q144 + q190) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q191
                         have q195 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
                         have q196 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q142 _ q195
                         have q197 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q40 _ q196
                         have q198 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q192 _ q197
                         have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q190 _ q198
                         let q200 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q142
                         let q201 := q200 + q40 + q192
                         have q202 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q193
                           (q201 + q190) 1 q199
                         have q203 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q194 q202 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                         have q204 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q184 q203
                         have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log (Real.exp
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                         have q209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q3)) _ q208
                         have q210 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q189 _ q209
                         have q211 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q153 _ q210
                         have q212 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q211
                         have q213 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q201 _ q212
                         have q214 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q153 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q34 q189 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q33 _ _ q146)))
                         have q215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q201 _ q214
                         have q216 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q213 q215 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q3 (@Real.exp_pos _) q180)
                         have q217 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 254361069273401501438872519055246738063359999999999999999999999999999999999999999999999999999999997821397441673316140176056874291811688487321426700 254361069273401501438872519055246738063359999999999999999999999999999999999999999999999999999999997821397441673316140176056874291811688487321426700 q28
                         have q218 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q217
                         have q219 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q189 + q34) _ q218
                         have q220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q219
                         have q221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q201 _ q220
                         have q222 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q3 q103
                         have q223 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q13
                         have q224 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                         have q225 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q224 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q3 q3 q128 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)))
                         have q226 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q223 q225
                         have q227 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q226 (Param.r_eq u.base)
                         have q228 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q222 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q227)
                         have q229 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q221
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 254361069273401501438872519055246738063359999999999999999999999999999999999999999999999999999999997821397441673316140176056874291811688487321426700 q201 _ _ q14
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 254361069273401501438872519055246738063359999999999999999999999999999999999999999999999999999999997821397441673316140176056874291811688487321426700 _ _ q192 q14
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 254361069273401501438872519055246738063359999999999999999999999999999999999999999999999999999999997821397441673316140176056874291811688487321426700 q40 q42 q200 q14 q16))) q228
                         have q230 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q216 q229
                         have q231 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q65 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2543610692734015014388725190552467380633599999999999999999999999999999999999999999999999999999999978213974416733161401760568742918116884873214267 q20 _ q21 q19
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2543610692734015014388725190552467380633599999999999999999999999999999999999999999999999999999999978213974416733161401760568742918116884873214267 2543610692734015014388725190552467380633599999999999999999999999999999999999999999999999999999999978213974416733161401760568742918116884873214267 q19))
                         let q232 := q29 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                         let q233 := q232 + (q189 + q34)
                         have q234 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q233 _ q231
                         have q235 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q200 + q42 + q192) _ q234
                         have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q192 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2543610692734015014388725190552467380633599999999999999999999999999999999999999999999999999999999978213974416733161401760568742918116884873214267 q200 _ q42 q11
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 2543610692734015014388725190552467380633599999999999999999999999999999999999999999999999999999999978213974416733161401760568742918116884873214267 q142 _ _ q11
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 2543610692734015014388725190552467380633599999999999999999999999999999999999999999999999999999999978213974416733161401760568742918116884873214267 q11)))
                         let q237 := q22 + q65
                         let q238 := q237 + q233
                         have q239 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q238 _ q236
                         have q240 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q222 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q227)
                         have q241 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q240
                         have q242 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                         have q243 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q13 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q242 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q13 q13 _ _ q223 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q13 99))
                         have q244 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q243 q129
                         have q245 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q244 (@And.left _ _ (@ParamV.P_bounds u))
                         have q246 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q241 q245
                         have q247 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q235 q239 q246
                         let q248 := OAI.NumberTheory.HeckeWeil.Money.scale 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999978141111454916215453271473655101789516595198267 q11
                         let q249 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q248 + q42
                         have q250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                           (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999930085584892423983296815053157068903274250240 (Real.log
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q94
                         have q251 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q250
                         have q252 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q249 _ q251
                         have q253 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q238 _ q252
                         have q254 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.payZero 254361069273401501438872519055246738063359999999999999999999999999999999999999999999999999999999997821397441673316140176056874291811688487321426700 _) q253 q182
                         have q255 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q247 q254
                         have q256 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q230 q255
                         let q257 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999930085584892423983296815053157068903274250240 (Real.log
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q5
                         let q258 := q249 + (q257 + q116)
                         have q259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q258 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q233 q237 q31
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q35 _ q232 q31 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q32 q189 q34 q31 q154)))
                         let q260 := q232 + q35
                         have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q260 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q65 _ q22 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q23 _ _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                         have q262 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q258 _ q261
                         have q263 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q14
                         have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q28) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q4)
                         have q268 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q14) _ q267
                         have q269 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q14) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q100 q28
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q28))
                         have q275 := fun (q264 : q28 = q4) (q265 : q28 ≤ q14) => have q270 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q268 q269 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q264) :); have q273 := (fun
                           (q266 : q14 < q4) => have q271 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q28 q14 q269 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q14
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q14)) q265) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q14 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q14
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q14)) q268 q266) :); have q272 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q270 q271 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q272 :) :);
                           (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q273 :)
                         have q276 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q275 q104 q228
                         have q277 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) _ _ _ q263 q182 q276
                         have q278 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q259 q262 q277
                         have q279 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 q24
                         have q280 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log q14)) _ q279
                         have q281 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ q280
                         have q282 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q260 _ q281
                         have q283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q258 _ q282
                         have q284 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (ParamV.P u ^ 300 :)
                         have q287 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 (ParamV.P u)
                         have q292 := fun (q285 : 0 < q6) => have q290 := (fun (q286 : ParamV.P u ≤ 0) => have q288 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q287 q286 :);
                           (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q288 q285 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q290 :)
                         have q298 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (ParamV.P u ^ 300 :)
                         have q299 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast (ell u))) _ q298
                         have q300 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q6) _ q299
                         have q301 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Nat.cast (ell u))
                         have q302 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (ParamV.P u ^ 300) :) _ q301
                         have q303 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q6) _ q302
                         have q309 := fun (q295 : (Nat.cast (ell u) = ParamV.P u ^ 300 :)) (q296 : Nat.cast (ell u) < q6) => have q304 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q300 q303
                           (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q295) :); have q307 := (fun (q297 : (q6 ≤ ParamV.P u ^ 300 :)) => have q305 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q6 q303 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)) q296)
                           (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q6 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q6 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)) q300 q297) :);
                           have q306 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q304 q305 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q306 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q307 :)
                         have q310 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
                         have q311 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
                         have q312 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q129 q311
                         have q313 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
                         have q314 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q312 q313
                         have q315 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q310 q314
                         have q316 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q126 q315
                         have q317 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q316 (ell_eq u)
                         have q322 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q249 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2948546709369931785910140973396271552266240 _ q257 q93 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2948546709369931785910140973396271552266240 _ _ q5 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 2948546709369931785910140973396271552266240 _)))
                         let q323 := q27 + q260
                         have q324 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q323 _ q322
                         let q325 := q249 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 (Real.log
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q5 + q93)
                         let q326 := q249 + (q257 + q93)
                         have q327 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 5 (q325 + q323) (q326 + q323) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q324
                         have q328 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q260 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q26 _ q22 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q23 _ q25 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                         have q329 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q326 _ q328
                         have q330 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q327 q329
                         have q331 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q260 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q22 _ q26 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q21 _ q20 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                         have q332 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q325 _ q331
                         have q333 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q11
                         let q335 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q14
                         have q337 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q14
                         have q342 := fun (q334 : 0 < q335) => have q340 := (fun (q336 : q14 ≤ 0) => have q338 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q337 q336 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q338 q334 :) :);
                           (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q340 :)
                         let q344 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q335
                         let q345 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q14
                         let q350 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q28
                         let q351 := q39 + q344 + q350
                         have q352 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q351 (q345 + q344 + q350) q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q39 q345 q344 q14
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q14)))
                         have q353 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q351 (q39 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q335 + q350) q335 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q350 q335
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q344 _ q39 q335 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q335)))
                         have q355 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q4
                         have q356 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q28) _ q355
                         have q357 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q39 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q335) _ q356
                         have q358 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q39 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q335) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q100 q28
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q28))
                         have q368 := fun (q343 : q344 = q345) (q346 : q28 = q4) (q347 : q28 ≤ q14) (q348 : 0 < q4) => have q354 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q352 q353
                           (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q343) :); have q359 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q357 q358 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q346) :);
                           have q360 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q354 q359 :); have q361 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q358 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q14
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q39 q345 _ q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q14))) q347 :); have q366 := (fun (q349 : q335 ≤ 0) =>
                           have q362 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q350 q335 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q344 _ q345 q335
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q335))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q349 :); have q363 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q350 _ q4 q356) q348) q362 :);
                           have q364 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q361 q363 :); have q365 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q360 q364 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q365 :) :);
                           (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q366 :)
                         have q369 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q14
                         have q370 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q368 q369 q104 q228 q182
                         have q371 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q342 q370
                         let q378 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q11 + q39
                         let q379 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q4 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q19 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q28)
                         let q380 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q11 + q345 + q379
                         have q381 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q378 + q379) q380 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q14 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q39 q345 _ q14
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q14)))
                         have q382 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q28) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q19)
                         have q383 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q4) _ q382
                         have q384 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q378 _ q383
                         have q386 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q28
                         have q387 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q19) _ q386
                         have q388 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ q387
                         have q389 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q378 _ q388
                         let q394 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q11 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q14
                         have q395 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q394 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q100 q19 q382)
                         have q396 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q14) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q11)
                         have q397 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q100 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q19 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q28)) _ q396
                         have q399 := OAI.NumberTheory.HeckeWeil.Money.payZero 68
                           (OAI.NumberTheory.HeckeWeil.Money.scale 2 q11 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q14 + (q100 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q19 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q28)))
                         have q400 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q19 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q28) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q4)
                         have q401 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q11 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q14) _ q400
                         have q403 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q394 + q379) q380 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 32 q394 _ q379 q14 (@OAI.NumberTheory.HeckeWeil.Money.payRight 32 _ q345 _ q14
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q14)))
                         have q410 := fun (q372 : q19 = q345) (q373 : q28 = q4) (q374 : q28 ≤ q14) (q375 : q19 ≤ q11) (q376 : 0 < q4) => have q385 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q381 q384
                           (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q372) :); have q390 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q378 q4
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q100 _ _ q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q4))) q389 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q373) :);
                           have q391 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q389 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q378 _ _ q14 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q39 _ _ q14
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q14))) q374 :); have q392 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q390 q391 :); have q393 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q385 q392 :);
                           have q398 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q395 q397 q375 :); have q402 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q399 q401 q376 :); have q408 := (fun
                           (q377 : q11 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q14) => have q404 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q394 _ q379 q11 q396) q403 q377 :);
                           have q405 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q402 q404 :); have q406 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q398 q405 :);
                           have q407 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q393 q406 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q407 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q408 :)
                         have q411 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q410 q48 q104 q228 q246 q182
                         have q412 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q14) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q14 _ q263 5) _ _ _ q333 q371 q411
                         have q413 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q330 q332 q412
                         let q414 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000002619833942924305230204521102617183459999744 (Real.log
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q5
                         let q415 := q414 + q93
                         have q416 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
                         have q417 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q248 _ q416
                         have q418 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q42 _ q417
                         have q419 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q415 _ q418
                         let q420 := q20 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log q11) + q26 + q260
                         have q421 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q420 _ q419
                         have q422 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q323 _ _ _ q331) q421
                         have q423 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q249 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 75482795759870253719299608918944551738015744 _ q414 q93 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 75482795759870253719299608918944551738015744 _ _ q5 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 75482795759870253719299608918944551738015744 _)))
                         have q424 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q420 _ q423
                         let q425 := q325 + q420
                         have q426 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q425 (q249 + q415 + q420) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q424
                         have q427 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q426
                         have q428 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q422 q427
                         have q429 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456
                           (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q248 + q42 + q415 + q323) q425
                           (Real.log q11 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q428
                         have q430 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q415 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q12 q42 q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q248 _ _ q11
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999978141111454916215453271473655101789516595198267 1733 q11)))
                         have q431 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q323 _ q430
                         have q432 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q333 128 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q14 _ q263 5) _ q11 _ q333 q371 q411)
                         have q433 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q429 q431 q432
                         have q434 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 q414 _ q9 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 _ _ q5 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000002619833942924305230204521102617183459999744 1179418683747972714364056389358508620906496 _)))
                         have q435 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q323 _ q434
                         have q436 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q43 + (q414 + q9) + q323) (q44 + q323) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q435
                         have q437 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q35 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q29 _ q138)
                         have q438 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q27 _ q437
                         have q439 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q438
                         have q440 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q436 q439
                         have q441 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                         have q442 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q441 2
                         let q453 := OAI.NumberTheory.HeckeWeil.Money.scale 529947600 q4
                         let q454 := q453 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q7
                         let q455 := OAI.NumberTheory.HeckeWeil.Money.scale 5299476 q19
                         let q456 := OAI.NumberTheory.HeckeWeil.Money.scale 529947600 q28
                         let q457 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q24 + q456
                         let q458 := q454 + (q455 + q457)
                         let q459 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5317200 q11
                         have q460 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 529947600 q14
                         have q461 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q460
                         have q462 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q459 _ q461
                         have q463 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q458 _ q462
                         let q464 := q39 + OAI.NumberTheory.HeckeWeil.Money.scale 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                         let q465 := q459 + q464
                         let q466 := OAI.NumberTheory.HeckeWeil.Money.scale 529947600 q14 + OAI.NumberTheory.HeckeWeil.Money.scale 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                         have q467 := OAI.NumberTheory.HeckeWeil.Money.payScale 5299476 100 (q465 + q458) (q459 + q466 + q458) q14 q463
                         have q468 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q465 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5299476 _ _ q454 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5299476 q455 _ q457 q19
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5299476 5299476 q19)))
                         let q470 := OAI.NumberTheory.HeckeWeil.Money.scale 10598952 q19
                         let q471 := q454 + (q470 + q457)
                         have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q471 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5317200 _ q459 q464 q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5317200 _ _ _ q11
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5317200 q11)))
                         let q473 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q11 + q464
                         have q474 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 300 (q473 + q471) (q465 + q471) q11 q472
                         have q475 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q454 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q457 _ q470 q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ q456 q24
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q24)))
                         have q476 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q473 _ q475
                         let q479 := OAI.NumberTheory.HeckeWeil.Money.scale 35448 q24 + q456
                         have q480 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 529947600 q4
                         have q481 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q7) _ q480
                         have q482 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q470 + q479) _ q481
                         have q483 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q473 _ q482
                         have q484 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q100 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q7) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 529947600 q479 _ q470 q28
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 529947600 q456 _ _ q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 529947600 529947600 q28)))
                         have q485 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q473 _ q484
                         have q487 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q470 + (OAI.NumberTheory.HeckeWeil.Money.scale 35448 q24 + OAI.NumberTheory.HeckeWeil.Money.scale 1059895200 q28)) _
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q115 _ q100 q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q7))
                         have q488 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q473 _ q487
                         let q489 := q100 + q115
                         let q490 := q489 + (q470 + (OAI.NumberTheory.HeckeWeil.Money.scale 35448 q24 + OAI.NumberTheory.HeckeWeil.Money.scale 1059895200 q28))
                         have q491 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 17724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                         have q492 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q39 _ q491
                         have q493 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q11) _ q492
                         have q494 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q490 _ q493
                         have q495 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q11
                         have q496 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q495
                         let q497 := q39 + OAI.NumberTheory.HeckeWeil.Money.scale 45448 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                         have q498 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q497 _ q496
                         have q499 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q490 _ q498
                         have q500 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q494 q499
                         have q503 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 1
                         have q504 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q11) _ q503
                         have q505 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q497 _ q504
                         have q506 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q490 _ q505
                         let q507 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q11
                         let q508 := q507 + q497 + q490
                         have q509 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q508 (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q11 + q497 + q490) 1 q506
                         have q510 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q490 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q497 _ q507 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q39 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 45448 10000 _)))
                         let q511 := q507 + (q39 + OAI.NumberTheory.HeckeWeil.Money.scale 55448 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                         have q512 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q508 (q511 + q490) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q510
                         have q517 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q489 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 529947600 q479 _ q470 q28 (@OAI.NumberTheory.HeckeWeil.Money.payRight 529947600 q456 _ _ q28
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 529947600 529947600 q28)))
                         have q518 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q511 _ q517
                         let q520 := OAI.NumberTheory.HeckeWeil.Money.scale 529947600 q14 + OAI.NumberTheory.HeckeWeil.Money.scale 55448 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                         have q521 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q507 + q520) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5299476 _ _ q489 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5299476 q455 q470 q479 q19
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5299476 5299476 q19)))
                         have q522 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q489 + (q455 + q479)) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5299476 q507 _ q520 q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5299476 _ _ _ q11
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 5299476 q11)))
                         let q525 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5317200 q11
                         let q526 := q525 + q520
                         have q527 := OAI.NumberTheory.HeckeWeil.Money.payZero 529947600 (q526 + (q489 + (q455 + q479)))
                         have q528 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q115 _ q480
                         have q529 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q455 + q479) _ q528
                         have q530 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q526 _ q529
                         have q532 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q24
                         have q533 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q456 _ q532
                         have q534 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q455 _ q533
                         have q535 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q453 + q115) _ q534
                         have q536 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q526 _ q535
                         have q537 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q455 + q457) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q115 _ q453 q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q7))
                         have q538 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q526 _ q537
                         have q540 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                         have q541 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 529947600 q14) _ q540
                         have q542 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q525 _ q541
                         have q543 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q458 _ q542
                         have q544 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 (q525 + q466 + q458) (q526 + q458) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q543
                         have q552 := fun (q443 : q19 = q345) (q444 : q24 = OAI.NumberTheory.HeckeWeil.Money.scale 300 q11) (q445 : q28 = q4) (q446 : q7 = Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q11)
                           (q447 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q448 : q28 ≤ q14) (q449 : q19 ≤ q11)
                           (q450 : 0 < q4) (q451 : q24 < q7) => have q469 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q467 q468 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q443) :);
                           have q477 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q474 q476 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q444) :); have q478 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q469 q477 :);
                           have q486 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q483 q485 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q445) :); have q501 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q446 :);
                           have q502 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q488 q500 q501 :); have q513 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q509 q512 q447 :);
                           have q514 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q502 q513 :); have q515 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q486 q514 :);
                           have q516 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q478 q515 :); have q519 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q518 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 529947600 q511 _ _ q14
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 529947600 _ _ q507 q14 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 529947600 q39 _ _ q14 q460))) q448 :);
                           have q523 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q521 q522 q449 :); have q524 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q519 q523 :);
                           have q531 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q527 q530 q450 :); have q539 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q536 q538 q451 :); have q550 := (fun
                           (q452 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q545 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q544
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q458 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q525 q459 q466 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ q503))) q452 :);
                           have q546 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q539 q545 :); have q547 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q531 q546 :);
                           have q548 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q524 q547 :); have q549 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q516 q548 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q549 :) :);
                           (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q550 :)
                         have q561 := fun (q1 : ¬2 * ParamV.P u ≤ Nat.cast (ell u)) => have q132 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q131 q1 :); have q133 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q132 :);
                           have q134 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q127 q133 :); have q135 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q134 :); have q136 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q135 :);
                           have q137 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q114 q125 q136 :); have q205 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q137 q204 :);
                           have q206 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q106 q205 :); have q207 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q83 q206 :);
                           have q293 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q292 q134 :); have q294 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 q293 :);
                           have q318 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q309 q317 q133 :); have q319 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q284 _ _ _
                           (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q6) q294 q318 :); have q320 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q283
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 q258 _ _ q7
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 _ _ q249 q7
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927137038183054051510904912183672631721984000 q116 q93 q257 q7 q108))) q319 :);
                           have q321 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q278 q320 :);
                           have q553 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q552 q48 q58 q104 q135 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower q228 q246 q182 q319 :);
                           have q554 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
                           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q442 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q553 :); have q555 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q323 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q415 q43 _
                           (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q9 q93 q414 _ q85))) q440 q554 :); have q556 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q433 q555 :);
                           have q557 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q413 q556 :); have q558 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q321 q557 :);
                           have q559 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q256 q558 :); have q560 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q207 q559 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q560 :)
                         exact Classical.byContradiction q561))) (p.prop.one_le.trans h.ple) h.killed (h.for_span hc)
    refine sp.symm.le.trans (Submodule.span_mono ?_)
    intro f hf
    exact ⟨hf.1.mono (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : ℝ := Nat.cast (ell u)
                          have q3 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                          have q4 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q3 2
                          have q10 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
                          have q11 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q10
                          have q17 := fun (q5 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                            (q6 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                            have q8 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _
                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _
                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q5 :); have q9 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _
                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _
                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q6 :); have q15 := (fun (q7 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q12 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _
                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q11 q7 :); have q13 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q9 q12 :);
                            have q14 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q8 q13 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q14 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q15 :)
                          have q18 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q17 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                          have q19 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q4 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q18
                          let q21 : ℝ := Nat.cast u.base.t
                          let q22 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q21
                          have q29 := fun (q20 : q22 ≤ 0) (q23 : 0 < q21) => have q27 := (fun (q24 : 0 < Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q25 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q24 q23 :);
                            (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q25 q20 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q27 :)
                          let q32 := Real.log (Nat.cast (Param.r u.base) * q2)
                          let q33 := q2 * Nat.cast c
                          let q34 := Real.log q33
                          let q36 := Real.log (Nat.cast (Param.r u.base))
                          let q37 := Real.log q2
                          let q39 := Real.log (Nat.cast c)
                          let q40 := Real.log (Nat.cast u.Y)
                          let q43 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q21)
                          let q46 := Real.log (q21 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
                          let q48 := Real.log q21
                          let q56 := OAI.NumberTheory.HeckeWeil.Money.scale 125 q22
                          let q57 := OAI.NumberTheory.HeckeWeil.Money.scale 125 q32
                          let q58 := q57 + OAI.NumberTheory.HeckeWeil.Money.scale 125 q37
                          let q59 := q56 + OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000 (Real.log 1) + q58
                          let q60 := OAI.NumberTheory.HeckeWeil.Money.scale 125 q36
                          let q61 := q60 + OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999987499999999999999999999999999999999999999999999999999999999962099775325304525112528665442508946318295040000
                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                          have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 294812135641128061283081175513698184200191999991336249999999999999999999999999999999999999999999999999999973727564255501096808004870884747201587842121728 42535295865117307932921825928971026431999999998750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                          have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q62
                          have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q61 _ q63
                          have q65 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q59 _ q64
                          let q66 := OAI.NumberTheory.HeckeWeil.Money.scale 125 q34 + OAI.NumberTheory.HeckeWeil.Money.scale 125 q39
                          let q67 := OAI.NumberTheory.HeckeWeil.Money.scale 125 q43
                          let q68 := q66 + (q67 + OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
                          let q69 := Real.log q22
                          let q70 := OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000 q69
                          let q71 := OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000 q48
                          let q72 := q70 + q71
                          let q73 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643200000000000 q46
                          let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643200000000000 q40
                          let q75 := q73 + (OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875 (Real.log (Real.exp
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q74)
                          let q76 := q72 + q75
                          let q77 := q68 + q76
                          have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q77 _ q65
                          let q79 := OAI.NumberTheory.HeckeWeil.Money.scale 294812135641128061283081175513698184200191999991336249999999999999999999999999999999999999999999999999999973727564255501096808004870884747201587842121728 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q61
                          let q80 := q79 + q59
                          let q81 := q80 + q77
                          let q82 := OAI.NumberTheory.HeckeWeil.Money.scale 294854670936993178591014097339627155226623999991334999999999999999999999999999999999999999999999999999999973727564255501096808004870884747201587842121728 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q61 + q59
                          have q83 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999875 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q81
                            (q82 + q77) 1 q78
                          have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999875 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                          have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                            (OAI.NumberTheory.HeckeWeil.Money.scale 294812135641128061283081175513698184200191999991336249999999999999999999999999999999999999999999999999999973727564255501096808004870884747201587842121728 1) _ q84
                          have q86 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q61 _ q85
                          have q87 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q59 _ q86
                          have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q77 _ q87
                          have q89 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999875 1 q81
                            (OAI.NumberTheory.HeckeWeil.Money.scale 294812135641128061283081175513698184200191999991336249999999999999999999999999999999999999999999999999999973727564255501096808004870884747201587842121728 1 + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999750
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q61 + q59 + q77)
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q88
                          have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999875 4253529586511730793292182592897102643199999999875 (Real.log (Real.exp
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                          have q92 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ q91
                          have q93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q73 _ q92
                          have q94 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q72 _ q93
                          have q95 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ q94
                          have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _ q95
                          have q99 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 42535295865117307932921825928971026432000 42535295865117307932921825928971026432000 (Real.log 1)
                          have q100 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q56 _ q99
                          have q101 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q58 _ q100
                          have q102 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ q101
                          let q103 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999750 (Real.log (Real.exp
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q74
                          let q104 := q68 + (q72 + (q73 + q103))
                          have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q102
                          have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643200000000000 _ _ q72 q46
                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643200000000000 _ q73 q103 q46 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643200000000000 q46)))
                          let q108 := q79 + (q56 + OAI.NumberTheory.HeckeWeil.Money.scale 85070591730234615865843651857942052864000 (Real.log 1) + q58)
                          have q109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q108 _ q107
                          let q110 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q46 + q103
                          let q111 := q72 + q110
                          let q112 := q108 + (q68 + q111)
                          have q113 := OAI.NumberTheory.HeckeWeil.Money.payScale 42535295865117307932921825928971026432000 100000000 q112 (q108 + q104) q46 q109
                          have q114 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 42535295865117307932921825928971026432000 q72 _ q110 q48
                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 42535295865117307932921825928971026432000 q71 _ q70 q48
                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 42535295865117307932921825928971026432000 42535295865117307932921825928971026432000 q48)))
                          have q115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q108 _ q114
                          let q116 := q70 + OAI.NumberTheory.HeckeWeil.Money.scale 85070591730234615865843651857942052864000 q48 + q110
                          let q117 := q68 + q116
                          have q118 := OAI.NumberTheory.HeckeWeil.Money.payScale 42535295865117307932921825928971026432000 1 q112 (q108 + q117) q48 q115
                          have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 125 q22
                          have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 85070591730234615865843651857942052864000 (Real.log 1)) _ q122
                          have q124 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q58 _ q123
                          have q125 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ q124
                          have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ q125
                          have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 125 125 q43
                          have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000 (Real.log (Real.log
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q127
                          have q129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q66 _ q128
                          have q130 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q129
                          let q131 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q22 + OAI.NumberTheory.HeckeWeil.Money.scale 85070591730234615865843651857942052864000 (Real.log 1)
                          let q132 := q131 + q58
                          let q133 := q79 + q132
                          have q134 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q133 _ q130
                          let q136 := OAI.NumberTheory.HeckeWeil.Money.scale 250 q43
                          let q137 := q136 + OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                          have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 125 q34
                          have q139 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 125 q39) _ q138
                          have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q137 _ q139
                          have q141 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q140
                          have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q133 _ q141
                          have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 q58 _ q131 q37 (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 _ _ q57 q37
                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 125 125 q37)))
                          let q144 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q34
                          let q145 := q144 + OAI.NumberTheory.HeckeWeil.Money.scale 125 q39
                          have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q145 + q137 + q116) _ q143
                          have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 q145 _ q137 q39 (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 _ _ q144 q39
                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 125 125 q39)))
                          have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q79 + (q131 + (q57 + OAI.NumberTheory.HeckeWeil.Money.scale 250 q37))) _ q147
                          have q149 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q146 q148
                          have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 125 q36
                          have q153 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                            (OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999987499999999999999999999999999999999999999999999999999999999962099775325304525112528665442508946318295040000 (Real.log
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q152
                          have q154 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                            (OAI.NumberTheory.HeckeWeil.Money.scale 294812135641128061283081175513698184200191999991336249999999999999999999999999999999999999999999999999999973727564255501096808004870884747201587842121728 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q153
                          have q155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q154
                          let q156 := q144 + OAI.NumberTheory.HeckeWeil.Money.scale 250 q39
                          let q157 := q156 + q137
                          let q158 := q157 + q116
                          have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q158 _ q155
                          have q160 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q159 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 q133 _ q158 q37 q143)
                          let q161 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q36
                          let q162 := q161 + OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999987499999999999999999999999999999999999999999999999999999999962099775325304525112528665442508946318295040000
                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                          let q163 := OAI.NumberTheory.HeckeWeil.Money.scale 294812135641128061283081175513698184200191999991336249999999999999999999999999999999999999999999999999999973727564255501096808004870884747201587842121728 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q162
                          have q164 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q163 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 q58 _ q131 q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 q57 _ _ q32
                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 125 125 q32)))
                          have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q158 _ q164
                          have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q111 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 42535295865117307932921825928971026432000 _ q137 q156 _
                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 42535295865117307932921825928971026432000 _ _ q136 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 42535295865117307932921825928971026432000 _)))
                          let q168 := q131 + (OAI.NumberTheory.HeckeWeil.Money.scale 250 q32 + OAI.NumberTheory.HeckeWeil.Money.scale 125 q37)
                          let q169 := q163 + q168
                          have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q169 _ q167
                          have q171 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q157 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 42535295865117307932921825928971026432000 q72 _ q110 q48
                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 42535295865117307932921825928971026432000 q71 _ q70 q48
                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 42535295865117307932921825928971026432000 42535295865117307932921825928971026432000 q48)))
                          have q172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q169 _ q171
                          have q173 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q170 q172
                          let q174 := q156 + (q136 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
                          have q175 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 42535295865117307932921825928971026432000 q72 _ q110 q69
                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 42535295865117307932921825928971026432000 q70 _ q71 q69
                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 42535295865117307932921825928971026432000 42535295865117307932921825928971026432000 q69)))
                          have q176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q169 _ q175
                          have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 42535295865117307932921825928971026432000 294812135641128061283081175513698184200191999991336249999999999999999999999999999999999999999999999999999973727521720205231690696937962921272616815689728 1
                          have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q181
                          have q183 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q162 _ q182
                          have q184 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ q183
                          let q185 := OAI.NumberTheory.HeckeWeil.Money.scale 85070591730234615865843651857942052864000 q69 + q71
                          let q186 := q174 + (q185 + q110)
                          have q187 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q186 _ q184
                          let q188 := OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q162 + q168 + q186
                          have q189 := OAI.NumberTheory.HeckeWeil.Money.payScale 42535295865117307932921825928971026431999999998749999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888 6931 q188
                            (q169 + q186) 1 q187
                          have q190 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999987499999999999999999999999999999999999999999999999999999999962099775325304525112528665442508946318295040000 425352958651173079329218259289710264319999999987499999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000
                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                          have q191 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q161 _ q190
                          have q192 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                            (OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q191
                          have q193 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ q192
                          have q194 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q186 _ q193
                          let q195 := OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q161 + OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999924194021062146584975026051047647126403153920000
                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q168 + q186
                          have q196 := OAI.NumberTheory.HeckeWeil.Money.payScale 42535295865117307932921825928971026431999999998749999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888 10000 q188 q195
                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q194
                          have q198 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999987499999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 425352958651173079329218259289710264319999999987499999999999999999999999999999999999999999999999999999999962099775325304525112528665442508946318295040000
                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                          have q199 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q161 _ q198
                          have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                            (OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q199
                          have q201 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ q200
                          have q202 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q186 _ q201
                          let q203 := q161 + OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999987499999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000
                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                          let q204 := OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q203 + q168 + q186
                          have q205 := OAI.NumberTheory.HeckeWeil.Money.payScale 42535295865117307932921825928971026431999999998749999999999999999999999999999999999999999999999999999999996209977532530452511252866544250894631829504 10000 q204 q195
                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q202
                          have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 42535295865117307932921825928971026432000 294854670936993178591014097339627155226623999991334999999999999999999999999999999999999999999999999999999973727564255501096808004870884747201587842121728 1
                          have q207 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q206
                          have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q203 _ q207
                          have q209 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ q208
                          have q210 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q186 _ q209
                          let q211 := OAI.NumberTheory.HeckeWeil.Money.scale 294854670936993178591014097339627155226623999991334999999999999999999999999999999999999999999999999999999973727606790796961925312803806573130558868553728 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q203 + q168
                          have q212 := OAI.NumberTheory.HeckeWeil.Money.payScale 42535295865117307932921825928971026431999999998749999999999999999999999999999999999999999999999999999999996209977532530452511252866544250894631829504 6932 q204
                            (q211 + q186) 1 q210
                          have q215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q211 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999875 _ _ q174 _
                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999875 _ q110 q185 _
                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999875 _ q103 _ _ q92)))
                          have q216 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643200000000000 4253529586511730793292182592897102643199999999875 q40
                          have q217 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875 (Real.log (Real.exp
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q216
                          have q218 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q46) _ q217
                          have q219 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q185 _ q218
                          have q220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _ q219
                          have q221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q211 _ q220
                          have q223 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999875 4253529586511730793292182592897102643200000000000 q40
                          have q224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875 (Real.log (Real.exp
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q223
                          have q225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q46) _ q224
                          have q226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q185 _ q225
                          have q227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _ q226
                          have q228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q211 _ q227
                          have q229 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643200000000000 q46
                          have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875 (Real.log (Real.exp
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875 q40) _ q229
                          have q231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q185 _ q230
                          have q232 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _ q231
                          have q233 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q211 _ q232
                          let q237 := q185 + (q73 + (OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875 (Real.log (Real.exp
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875 q40))
                          have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q127
                          have q239 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q156 _ q238
                          have q240 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q237 _ q239
                          have q241 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q211 _ q240
                          let q242 := q67 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                          have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
                            (OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999987499999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 (Real.log
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q152
                          have q244 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                            (OAI.NumberTheory.HeckeWeil.Money.scale 294854670936993178591014097339627155226623999991334999999999999999999999999999999999999999999999999999999973727606790796961925312803806573130558868553728 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q243
                          have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ q244
                          have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q156 + q242 + q237) _ q245
                          have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 125 125 q39
                          have q249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q144 _ q248
                          have q250 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q249
                          have q251 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q237 _ q250
                          let q252 := OAI.NumberTheory.HeckeWeil.Money.scale 294854670936993178591014097339627155226623999991334999999999999999999999999999999999999999999999999999999973727606790796961925312803806573130558868553728 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q60 + OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999987499999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000
                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                          let q253 := q252 + q168
                          have q254 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q253 _ q251
                          have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999875 125 q40
                          have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875 (Real.log (Real.exp
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q255
                          have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q73 _ q256
                          have q258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q185 _ q257
                          let q259 := q145 + q242
                          have q260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q259 _ q258
                          have q261 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q253 _ q260
                          have q264 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 q58 _ q131 q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 q57 _ _ q32
                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 125 125 q32)))
                          let q265 := q185 + q75
                          have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q259 + q265) _ q264
                          have q268 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q75 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 42535295865117307932921825928971026432000 q70 _ q71 q69
                            (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 42535295865117307932921825928971026432000 42535295865117307932921825928971026432000 q69))
                          let q269 := q66 + q242
                          have q270 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q269 _ q268
                          let q271 := q60 + OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999987499999999999999999999999999999999999999999999999999999999962099690254712794877912799598857088376242176000
                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                          let q272 := OAI.NumberTheory.HeckeWeil.Money.scale 294854670936993178591014097339627155226623999991334999999999999999999999999999999999999999999999999999999973727564255501096808004870884747201587842121728 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q271
                          let q273 := q272 + q132
                          have q274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q273 _ q270
                          have q275 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 294854670936993178591014097339627155226623999991334999999999999999999999999999999999999999999999999999999973727564255501096808004870884747201587842121728 42535295865117307932921825928971026432000 1
                          have q276 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q275
                          have q277 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q271 _ q276
                          have q278 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q277
                          let q279 := q269 + q265
                          have q280 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q279 _ q278
                          have q281 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q274 q280
                          have q282 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999987499999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 5444517870735015415413993718908291383296000
                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                          have q283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q60 _ q282
                          have q284 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                            (OAI.NumberTheory.HeckeWeil.Money.scale 294854670936993178591014097339627155226623999991334999999999999999999999999999999999999999999999999999999973727606790796961925312803806573130558868553728 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q283
                          have q285 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q284
                          have q286 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q279 _ q285
                          let q287 := q252 + q132
                          let q288 := q287 + q279
                          have q289 := OAI.NumberTheory.HeckeWeil.Money.payScale 42535295865117307932921825928971026432000 128 q288
                            (OAI.NumberTheory.HeckeWeil.Money.scale 294854670936993178591014097339627155226623999991334999999999999999999999999999999999999999999999999999999973727606790796961925312803806573130558868553728 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q271 + q132 + q279) (Real.log
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q286
                          have q290 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q289
                          have q291 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q281 q290
                          let q292 := q269 + q76
                          have q293 := OAI.NumberTheory.HeckeWeil.Money.payScale 125 340282366920938463463374607431768211456 (q273 + q292) q288 (q69 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (Real.log
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q291
                          have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999987499999999999999999999999999999999999999999999999999999999962099690254712794877912799598857088376242176000 85070591730234615865843651857942052864000
                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                          have q296 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q60 _ q295
                          have q297 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                            (OAI.NumberTheory.HeckeWeil.Money.scale 294854670936993178591014097339627155226623999991334999999999999999999999999999999999999999999999999999999973727564255501096808004870884747201587842121728 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999875
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q296
                          have q298 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q59 _ q297
                          have q299 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q292 _ q298
                          have q300 := OAI.NumberTheory.HeckeWeil.Money.payScale 42535295865117307932921825928971026432000 2 (q272 + q59 + q292) (q82 + q292) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q299
                          have q301 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q76 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 42535295865117307932921825928971026432000 q242 _ q66 _
                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 42535295865117307932921825928971026432000 _ _ q67 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 42535295865117307932921825928971026432000 _)))
                          have q302 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q82 _ q301
                          have q303 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q300 q302
                          have q312 := fun (q30 : Real.log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q31 : q32 < q34) (q35 : q32 = q36 + q37) (q38 : q39 ≤ q40) (q41 : q34 = q37 + q39) (q42 : q43 ≤ q36) (q44 : q43 = q22) (q45 : q40 ≤ q46)
                            (q47 : OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q46 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q48) (q49 : Real.log (Real.exp
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q40) (q50 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q51 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000
                            (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q52 : Real.log 1 = 0) (q53 : Real.log (Real.exp
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                            (q54 : OAI.NumberTheory.HeckeWeil.Money.scale 1
                            (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) =>
                            have q90 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q83 q89 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q54) :); have q97 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q88 q96
                            (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q53) :); have q98 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q90 q97 :); have q106 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                            (@OAI.NumberTheory.HeckeWeil.Money.payZero 42535295865117307932921825928971026432000 _) q105 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q52) :);
                            have q119 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q113 q118 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q47) :); have q120 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q106 q119 :);
                            have q121 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q98 q120 :); have q135 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q126 q134 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q44) :);
                            have q150 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q142 q149 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q34 _ q41) :); have q151 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q135 q150 :);
                            have q166 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q160 q165 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q32 _ q35) :);
                            have q197 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q189 q196 q51 :); have q213 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q205 q212 q50 :);
                            have q214 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q197 q213 :); have q222 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q215 q221 q49 :);
                            have q234 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q228 q233 q45 :); have q235 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q222 q234 :);
                            have q236 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q214 q235 :); have q247 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q241 q246 q42 :);
                            have q262 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q254 q261 q38 :); have q263 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q247 q262 :);
                            have q267 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q266 (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 _ _ _ q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 q259 _ q265 q34
                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 q145 q66 q242 q34 q139))) q31 :); have q304 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                            (@OAI.NumberTheory.HeckeWeil.Money.payLeft 42535295865117307932921825928971026432000 _ _ q292 _
                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 42535295865117307932921825928971026432000 q59 _ q272 _ q101)) q303 q30 :); have q310 := (fun (q55 : 0 < q22) =>
                            have q177 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q173 q176 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q69 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ q21 q55)) :);
                            have q178 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q166 q177 :); have q179 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q151 q178 :);
                            have q180 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q121 q179 :); have q294 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q293 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 125 q273 _ q292 q22
                            (@OAI.NumberTheory.HeckeWeil.Money.payRight 125 q132 _ q272 q22 q124)) (@OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ q22 q69 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q22) 128 q55) :);
                            have q305 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q294 q304 :); have q306 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q267 q305 :);
                            have q307 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q263 q306 :); have q308 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q236 q307 :);
                            have q309 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q180 q308 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q309 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q310 :)
                          have q313 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                          have q314 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q21 q313
                          have q315 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                          have q316 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                          have q317 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q316 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q21 q21 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q21)))
                          have q318 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q315 q317
                          have q319 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q318 (Param.r_eq u.base)
                          have q320 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q314 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q319)
                          have q328 := fun (q321 : 0 < q33) (q322 : @LE.le ℝ _ 0 (Nat.cast c)) => have q326 := (fun (q323 : q2 ≤ 0) => have q324 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q323 q322 :);
                            (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q324 q321 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q326 :)
                          have q329 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q315
                          have q330 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                          have q331 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q329 q330
                          have q332 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast c) q2
                          have q333 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1 (Nat.cast (Param.r u.base))
                          have q334 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q333 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                          have q335 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (ParamV.X u * 1 * q2) _ _ q332 q334
                          have q339 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast c)
                          have q340 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q339
                          have q352 := fun (q345 : 0 < q33) (q346 : 0 ≤ q2) => have q350 := (fun (q347 : @LE.le ℝ _ (Nat.cast c) 0) => have q348 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q346 q347 :);
                            (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q348 q345 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q350 :)
                          have q354 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast u.Y)
                          have q355 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q339 q354
                          have q356 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q355 hc
                          have q359 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q314 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q319)
                          have q360 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q21 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                          have q361 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q360 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q313)
                          have q362 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                          have q363 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                          have q364 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                          have q365 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                          have q366 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q365 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                            (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                          have q367 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q363 q366
                          have q368 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q367 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                          have q369 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q362 q368
                          have q370 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q369
                          have q371 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q370 q354
                          have q372 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q371 (ParamV.y_big u)
                          have q373 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q372
                          have q374 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q21
                          have q375 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
                          have q376 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
                          have q377 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
                          have q378 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
                          have q379 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
                          have q380 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q378 q379
                          have q381 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
                          have q382 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                          have q383 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q381 q382
                          have q384 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q380 q383
                          have q385 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q377 q384
                          have q386 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q385
                          have q387 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
                          have q388 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q386 q387
                          have q389 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q363 q388
                          have q390 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
                          have q391 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q389 q390
                          have q392 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q376 q391
                          have q393 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q375 q392
                          have q394 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q374 q393
                          have q395 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q354 q394
                          have q396 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q395 (ParamV.y_small u)
                          have q397 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q373 q396
                          have q398 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q374
                          have q399 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q398
                          have q400 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                          have q404 := fun (q1 : ¬Nat.cast c * q2 ≤ ParamV.X u * 1 * q2) => have q336 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q335 q1 :); have q337 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q336 :);
                            have q338 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q331 q337 :); have q341 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q328 q338 q340 :);
                            have q342 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q320 q341 :); have q343 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q342 q337 :);
                            have q344 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q342 :); have q353 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q352 q338 q330 :);
                            have q357 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q353 q356 :); have q358 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q338 :); have q401 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q312
                            (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q4 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q18) q343 q344 q357 q358 q359 q361 q397 q399
                            (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (@Real.exp_pos _) q372) OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q400 :);
                            have q402 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q29 q401 (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ q21 (@Real.exp_pos _) (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _
                            (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q21 _ q21 q370 q374) (@Param.t_big _))) :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q19 q402 :)
                          exact Classical.byContradiction q404)), fun e i => hf.2 e _ (mem_pair.mp i.property)⟩

end SAV.Approx
