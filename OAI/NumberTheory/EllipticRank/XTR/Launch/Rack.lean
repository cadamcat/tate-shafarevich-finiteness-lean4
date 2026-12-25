-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Stock
public import OAI.NumberTheory.EllipticRank.XTR.Grade
public import OAI.NumberTheory.EllipticRank.XTR.Dither.Rank
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Tray

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open Dither
open HX.Obj Tally

abbrev height := QN 509400000
abbrev courses := height-1
abbrev breadth := QN 509600000
abbrev tread := (Q 509200000)⁻¹
abbrev depth := courses * tread / 2
abbrev skips := QN 509050000


abbrev Throw := HFin breadth
abbrev Level := HFin (courses+1)
abbrev Jog := HFin skips
abbrev Rain := Throw ×ᵢ Level ×ᵢ Jog
abbrev Samples (T : NSA.Obj.{0}) := T ×ᵢ Rain

theorem count : courses+1=height := by unfold courses; (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 := height - 1
                                                        let q3 := q2 + 1
                                                        let q4 := fixed ℝ
                                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q6 : Tropic.Kit := { K := NSA.Obj.El q4, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                        let q7 := Tropic.Step.zero q6
                                                        let q8 := Q 509400000
                                                        let q10 : (Hy ℝ) := hnatCast q3
                                                        let q11 : (Hy ℝ) := hnatCast (QN 509400000)
                                                        let q12 := Tropic.Op.sub q6 q10 q11
                                                        let q13 : (Hy ℝ) := hnatCast 1
                                                        let q14 := hnatCast height - q13
                                                        let q15 := max q14 0
                                                        let q16 := Tropic.Op.sub q6 q15 q14
                                                        have q17 := Tropic.X.Map.eq q6 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal q3 height
                                                        let q18 := Tropic.Step.one q6
                                                        have q19 := Tropic.Op.aliasEq q6 q13 q18 Cash.NSARules.nat_one
                                                        have q20 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                        have q21 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                                                        let q22 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                        have q23 := Tropic.X.NF.scale q6 q18 q13 q22 q22 0 1 0 0 rfl q19 (Tropic.X.NF.one q6) q21
                                                        have q24 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        let q25 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                        have q26 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q25)
                                                        have q27 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q24 q26
                                                        have q28 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q11 q13) (Tropic.X.NF.atom q6 q11) q23 q27
                                                        have q29 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q30 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        let q31 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                        let q32 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q31
                                                        have q33 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q32
                                                        have q34 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q30 q33
                                                        have q35 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q32
                                                        have q36 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q34 q29 q35
                                                        have q37 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q15 q14) (Tropic.X.NF.atom q6 q15) q28 q36
                                                        let q38 : (Hy ℝ) := hnatCast q2
                                                        have q39 := Tropic.Op.aliasEq q6 q38 q15 (Cash.NSARules.nat_sub height 1)
                                                        have q40 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q31
                                                        have q41 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 (@Eq.refl Bool true)
                                                        have q42 := Tropic.X.NF.scale q6 q15 q38 q32 q32 0 1 0 0 (@Eq.refl Bool true) q39 (Tropic.X.NF.atom q6 q15) q41
                                                        have q43 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q32 q22
                                                        let q44 := q38 + q13
                                                        let q45 := @Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q22 q32
                                                        have q46 := Tropic.X.NF.add q6 q38 q13 q44 q32 q22 q45 rfl q42 q23 q43
                                                        have q47 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q22 q32
                                                        have q48 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q21 q41 q47
                                                        have q49 := Tropic.X.NF.scale q6 q44 q10 q45 q45 0 1 0 0 rfl (@Tropic.Op.aliasEq q6 q10 _ (@Cash.NSARules.nat_add q2 _)) q46 q48
                                                        have q50 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q45
                                                        have q51 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q29 q50
                                                        have q52 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q10 q11) q49 (Tropic.X.NF.atom q6 q11) q51
                                                        have q60 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) _ (Tropic.Op.subRow q6 q15 q7) (Tropic.X.NF.atom q6 q15) rfl q35
                                                        have q61 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q63 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q8 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4)
                                                          (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q64 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q63 q26
                                                        have q65 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q11 q8) (Tropic.X.NF.atom q6 q11) (Tropic.X.NF.atom q6 q8) q64
                                                        have q66 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q11 q8) (@QN_cast _))
                                                        have q67 := Tropic.X.Map.gap q6 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal q3 height rfl
                                                        have q69 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                        have q70 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q30 q61 q69
                                                        have q71 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q70 q29 q69
                                                        have q73 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q74 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q75 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q4)
                                                          (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q31) q22 q32 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) (@Cash.Proof.z
                                                          (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) q24 q74 q69
                                                        have q76 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q75 q73 q69
                                                        have q80 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q45 (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q25)
                                                        have q81 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q43 q80
                                                        have q82 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 q18) q52 (Tropic.X.NF.one q6) q81
                                                        let q84 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q8 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4)
                                                          (Tropic.X.NF.setup q6)))
                                                        have q85 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q84 q32
                                                        have q86 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q84 q32)
                                                        have q87 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q85 q73 q86
                                                        have q89 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q84
                                                        have q90 := @Cash.Proof.right1 (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q84 q32 (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q31) (@Cash.Proof.z (NSA.Obj.El q4)
                                                          (Tropic.X.NF.setup q6)) q84 q74 q89
                                                        have q93 := fun (q1 : ¬q3 = height) => have q55 := (fun (q9 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q12 q16) => have q53 := (Tropic.X.D.donePos _ _ _ _
                                                          (Tropic.X.D.small _ false _ false _ _ q37 q9) q52 :); have q54 := (@Iff.mpr (q3 = height) (Tropic.Good q6 false false q12) q17 q53 :); (q1 q54 :) :); have q57 := (fun
                                                          (q56 : Tropic.Good q6 false false q12) => q1 (@Iff.mpr _ _ q17 q56) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q57 :);
                                                          have q59 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q15 q7) true (Tropic.Op.maxComp q6 q14 q7 q58) :); have q62 := (Tropic.X.D.negate q6 true q8 q32 (@Cash.Proof.leaf
                                                          (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q31) (Tropic.X.D.good _ _ q8 _ _ _ q60 q59) q61 :); have q79 := (fun (q68 : Tropic.Good q6 true true q12) =>
                                                          have q72 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q52 q68) q71 :); have q77 := (Tropic.Step.sign_zero _ q16 (Tropic.Op.maxX q6 q14 q7)
                                                          (Tropic.X.D.doneNeg _ _ _ _ _ q72 q37 q76) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q57 q77 :) :); have q83 := (Tropic.X.D.good _ true q8 false _ _ q82
                                                          (Tropic.X.Gap.pos q6 q12 q67 q79) :); have q88 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q8 _ _ _ q65 q66) q83 q87 :); have q91 := (Tropic.X.D.doneNeg _ _ _ _ _
                                                          (Tropic.X.D.plus _ _ _ _ _ _ q62 q88 q90) (Tropic.X.NF.atom q6 q8) q63 :);
                                                          (@Iff.mp (0 < q8) (¬Tropic.Good q6 true true q8) (Tropic.Op.ltNot q6 q7 q8) (@And.left _ _ (@Q_large _)) q91 :)
                                                        exact Classical.byContradiction q93)

theorem cast_courses :
    (courses:ℝˢ) = height - (1:ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Hy ℝ) := hnatCast courses
                                          let q3 : (Hy ℝ) := hnatCast height - 1
                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                          let q6 : (Hy ℝ) := hnatCast (courses + 1)
                                          let q7 : (Hy ℝ) := hnatCast (QN 509400000)
                                          let q8 : (Hy ℝ) := hnatCast 1
                                          let q9 := Tropic.Step.one q5
                                          have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                          have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                          let q12 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                          have q13 := Tropic.X.NF.scale q5 q9 q8 q12 q12 0 1 0 0 rfl (Tropic.Op.aliasEq q5 q8 q9 Cash.NSARules.nat_one) (Tropic.X.NF.one q5) q11
                                          let q14 := q2 + q8
                                          let q15 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                          let q16 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q15
                                          have q17 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q16 q12
                                          let q18 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q12 q16
                                          have q19 := Tropic.X.NF.add q5 q2 q8 q14 q16 q12 q18 (@Eq.refl (Hy ℝ) q14) (Tropic.X.NF.atom q5 q2) q13 q17
                                          have q20 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q15
                                          have q21 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                                          have q22 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q12 q16
                                          have q23 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q11 q21 q22
                                          have q24 := Tropic.X.NF.scale q5 q14 q6 q18 q18 0 1 0 0 rfl (@Tropic.Op.aliasEq q5 q6 _ (@Cash.NSARules.nat_add _ _)) q19 q23
                                          have q25 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q12
                                          let q26 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                          have q27 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q28 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q27 q25
                                          have q29 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q28 q22
                                          have q30 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q6 q7) q24 (Tropic.X.NF.atom q5 q7) q29
                                          have q31 := Tropic.X.Map.eq q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (courses + 1) height
                                          have q32 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q6 q7)) q31 count
                                          let q33 := Tropic.Op.sub q5 q2 q3
                                          have q34 := Tropic.X.D.good _ _ q33 _ _ _ q30 (Tropic.Step.of_zero _ _ false q32)
                                          have q35 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q36 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q26)
                                          have q37 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q35 q36
                                          have q38 := Tropic.X.NF.sub _ _ _ q3 _ _ _ (Tropic.Op.subRow q5 q7 q9) (Tropic.X.NF.atom q5 q7) (Tropic.X.NF.one q5) q37
                                          have q39 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q16
                                          have q40 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q41 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                          have q42 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q40 q27 q41
                                          have q43 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q42 q39
                                          have q44 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q3) (Tropic.X.NF.atom q5 q2) q38 q43
                                          have q45 := Tropic.X.D.good _ _ q33 _ _ _ q30 (Tropic.Step.of_zero _ _ true q32)
                                          have q46 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q47 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q42 q46 q41
                                          have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q49 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q50 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ)
                                            (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q26) q12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q26) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ)
                                            (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q35 q49 q41
                                          have q51 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q50 q48 q41
                                          have q52 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q45 q47) q44 q51
                                          have q53 := Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q34 q44) q52
                                          have q54 := @Iff.mpr _ (Tropic.Good q5 false false q33) (Tropic.Op.eqSub q5 q2 q3) q53
                                          exact Classical.byContradiction (fun (q1 : ¬q2 = q3) => q1 q54))

scoped instance : Nonempty Level := by (suffices q0 : ∀ (capture : ℕ), @Nonempty (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HSub.hSub ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 509400000) q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@instSubHy._proof_1 ℕ instSubNat height 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)
                                             (@Transfer.tr_std q1 ℕ _)) :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ courses _ (fun i => q2 i - 1) (@Transfer.Prog.models_empty q1) q4 :);
                                             have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q5 (@Transfer.tr_std q1 ℕ 1) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@instAddHy._proof_1 ℕ instAddNat courses 1) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (courses + 1) _ (fun i => q2 i - 1 + 1)
                                             (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q11 := (Transfer.finish _ _ (Transfer.tr_nonempty Level _ q9) (fun
                                             (q10 : ShelfModel.Sample) => q0 (q2 q10)) :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :)
                                           exact Transfer.doneClose _ _ q14); intro capture); infer_instance
scoped instance : Nonempty Jog := by
  have : 0 < skips := by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                          let q4 := Q 509050000
                          let q5 : (Hy ℝ) := hnatCast (QN 509050000)
                          have q9 := Tropic.Op.aliasEq q3 (hnatCast 0) (Tropic.Step.zero q3) Cash.NSARules.nat_zero
                          have q10 := @Cash.Proof.mzr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                          have q11 := Tropic.X.NF.scale q3 (Tropic.Step.zero q3) (hnatCast 0) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) 0 1 0 0 rfl q9 rfl q10
                          have q12 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                            (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                          have q13 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q5 (hnatCast 0)) (Tropic.X.NF.atom q3 q5) q11 q12
                          have q15 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                            (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q16 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                            (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q19 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                            (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q20 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                            (Tropic.X.NF.setup q3) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                          have q21 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q19 q20
                          have q22 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q5 q4) (Tropic.X.NF.atom q3 q5) (Tropic.X.NF.atom q3 q4) q21
                          have q23 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q5 q4) (@QN_cast _))
                          have q24 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                            (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                          have q25 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q16 q24
                          have q29 := fun (q1 : ¬0 < skips) => have q8 := (fun (q6 : ¬Tropic.Good q3 true true (Tropic.Op.sub q3 q5 (hnatCast 0))) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.strict q3 _ _ _ _) q6) :);
                            have q14 := (Tropic.X.D.good _ _ q5 _ _ _ q13 (Classical.byContradiction q8) :); have q17 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q14 q15) (Tropic.X.NF.atom q3 q5) q16 :);
                            have q18 := (Tropic.X.D.good q3 true q4 true q5 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q5 (nat_lit 1)
                            (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (Tropic.X.NF.atom q3 q5) q17 :); have q26 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q18 q15)
                            (Tropic.X.D.good _ _ q4 _ _ _ q22 q23) q25 :); have q27 := (Tropic.X.D.doneNeg _ _ _ _ _ q26 (Tropic.X.NF.atom q3 q4) q19 :);
                            (@Iff.mp (0 < q4) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q4) (@And.left _ _ (@Q_large _)) q27 :)
                          exact Classical.byContradiction q29)
  (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → Nonempty (Fin capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q15 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q13 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 (QN 509050000) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ skips _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q12 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.tr_nonempty Jog _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ _ q2 q3 q7))) :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 _ (q8 q10)) :); (Transfer.doneBase q7.stage _ q11 :) :); (Transfer.dischargeProof _ _ _ this _ q6 q12 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
      exact Transfer.doneClose _ _ q15); clear this; intro capture this); exact Fin.pos_iff_nonempty.mp this
scoped instance : Nonempty Throw := by
  have : 0 < breadth := by (set_option backward.isDefEq.respectTransparency false in
                            let q2 := fixed ℝ
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q5 := Tropic.Step.zero q4
                            let q6 := Q 509600000
                            let q7 : (Hy ℝ) := hnatCast (QN 509600000)
                            have q11 := Tropic.Op.aliasEq q4 (hnatCast 0) q5 Cash.NSARules.nat_zero
                            have q12 := @Cash.Proof.mzr (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4)))
                            have q13 := Tropic.X.NF.scale q4 q5 (hnatCast 0) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) 0 1 0 0 rfl q11 rfl q12
                            let q14 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))
                            let q15 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q14
                            have q16 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q15
                            have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q7 (hnatCast 0)) (Tropic.X.NF.atom q4 q7) q13 q16
                            have q19 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q21 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q24 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩)
                              (⟨1, 0, 0⟩) rfl
                            have q25 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q15
                            have q26 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q6 (nat_lit 1)
                              (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4)))) q15 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q6 (nat_lit 1)
                              (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4)))) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) q15 q24 q25
                            have q27 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q7 q6) (Tropic.X.NF.atom q4 q7) (Tropic.X.NF.atom q4 q6) q26
                            have q28 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q7 q6) (@QN_cast _))
                            have q29 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q6 (nat_lit 1)
                              (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))))
                            have q30 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q21 q29
                            have q34 := fun (q1 : ¬0 < breadth) => have q10 := (fun (q8 : ¬Tropic.Good q4 true true (Tropic.Op.sub q4 q7 (hnatCast 0))) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.strict q4 _ _ _ _) q8) :);
                              have q18 := (Tropic.X.D.good _ _ q7 _ _ _ q17 (Classical.byContradiction q10) :); have q20 := (Tropic.X.D.negate q4 true q7 q15 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4)
                              (⟨0, 1, 0⟩) q14) q18 q19 :); have q22 := (Tropic.X.D.doneNeg q4 true q7 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q14) q15 q20 (Tropic.X.NF.atom q4 q7) q21 :);
                              have q23 := (Tropic.X.D.good q4 true q6 true q7 q15 (Tropic.X.NF.atom q4 q7) q22 :); have q31 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q23 q19) (Tropic.X.D.good _ _ q6 _ _ _ q27 q28) q30 :);
                              have q32 := (Tropic.X.D.doneNeg _ _ _ _ _ q31 (Tropic.X.NF.atom q4 q6) q24 :); (@Iff.mp (0 < q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 q5 q6) (@And.left _ _ (@Q_large _)) q32 :)
                            exact Classical.byContradiction q34)
  (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → Nonempty (Fin capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q15 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q13 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 (QN 509600000) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ breadth _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q12 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.tr_nonempty Throw _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ _ q2 q3 q7))) :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 _ (q8 q10)) :); (Transfer.doneBase q7.stage _ q11 :) :); (Transfer.dischargeProof _ _ _ this _ q6 q12 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
      exact Transfer.doneClose _ _ q15); clear this; intro capture this); exact Fin.pos_iff_nonempty.mp this

variable (G : Scale) [Deep G]

scoped instance : G.Small Level := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1
                                                         let q2 : (Hy ℝ) := hnatCast (courses + 1)
                                                         have q3 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 510000000 rfl
                                                         let q4 := fixed ℝ
                                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q6 : Tropic.Kit := { K := NSA.Obj.El q4, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                         let q7 := Q 509400000
                                                         let q8 := Q 510000000
                                                         let q9 := Tropic.Step.one q6
                                                         have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (Q_gap q3)
                                                         have q11 := Tropic.Step.cmp_link q6 (Scale.v G) q8 q9 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                         let q12 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => q2) (Tropic.fork q6 3 (fun h =>
                                                           Tropic.Step.cost q6 q7) fun h => q7)) }
                                                         let q13 := Tropic.Step.two q6
                                                         have q14 := @Iff.mp _ (¬Tropic.Cmp q6 q13 q8 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                         have q15 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q13 q7) (Scale.v G))
                                                         have q16 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 1 q8 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q9 9 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                           (Tropic.Mag.rightMark _ _ _ _ q15)
                                                         have q17 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))) 9 rfl rfl
                                                         have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q9 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q8 9 rfl rfl) q14 q11 _ q16 q17
                                                         have q19 := Tropic.Mag.joinOut _ _ _ _ q18 (@Tropic.Mag.forceOut q6 q12 _ q7 q9 _ (Tropic.spot_intro q6 q12 0 q9 9 rfl rfl) q8 _
                                                           (Tropic.spot_intro q6 q12 1 q8 9 rfl rfl) q10 q11 _ q16 q17)
                                                         have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q12 _ _ (@Tropic.Mag.ofOne q6 q12 _ (Tropic.spot_intro q6 q12 0 q9 9 rfl rfl))) _ (@Tropic.Mag.marked q6 q12 _ q7 _
                                                           (@Tropic.spot_intro q6 q12 3 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ q13 q7 (@Tropic.Mag.leftMark q6 _ _ _ q15)))
                                                         have q23 := fun (q21 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _))
                                                           (Tropic.Step.of_zero q6 q7 true q21)
                                                         have q24 := Tropic.spot_intro q6 q12 3 (Tropic.Step.cost q6 q7) 9 rfl rfl
                                                         have q25 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 _ _ _ q15)
                                                         have q26 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q6 q12 4 q7 9 rfl rfl) _ _ q24 (Tropic.Step.cost_lb q6 q7) q23 q25
                                                         let q28 : (Hy ℝ) := hnatCast courses
                                                         let q29 : (Hy ℝ) := hnatCast (QN 509400000)
                                                         have q30 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         let q31 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q29 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                         have q32 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q31)
                                                         have q33 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q30 q32
                                                         have q34 := Tropic.X.NF.sub _ _ _ (hnatCast height - 1) _ _ _ (Tropic.Op.subRow q6 q29 q9) (Tropic.X.NF.atom q6 q29) (Tropic.X.NF.one q6) q33
                                                         have q35 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q36 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         let q37 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q28 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                         let q38 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q37
                                                         have q39 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q38
                                                         have q40 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q36 q39
                                                         have q41 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q38
                                                         have q42 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q40 q35 q41
                                                         have q43 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q28 (hnatCast height - 1)) (Tropic.X.NF.atom q6 q28) q34 q42
                                                         have q44 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q28 _) cast_courses)
                                                         have q45 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                         have q46 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q47 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q36 q46 q45
                                                         have q48 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q47 q35 q45
                                                         have q49 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q43 q44) q48
                                                         let q50 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                         have q51 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q52 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q51 q32
                                                         have q53 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q29 q7) (Tropic.X.NF.atom q6 q29) (Tropic.X.NF.atom q6 q7) q52
                                                         have q54 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q29 q7) (@QN_cast _))
                                                         have q55 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q56 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q50) (@Cash.Proof.leaf (NSA.Obj.El q4)
                                                           (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q31) (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q50) (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6)
                                                           (⟨0, 1, 0⟩) q31) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (NSA.Obj.El q4)
                                                           (Tropic.X.NF.setup q6)) q51 q55 q45
                                                         have q57 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q53 q54) q56
                                                         have q58 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q60 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q31)
                                                         have q61 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q51 q60
                                                         have q63 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6)
                                                           (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q37))
                                                         have q64 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q55 q63
                                                         let q65 : (Hy ℝ) := hnatCast 1
                                                         have q66 := Tropic.Op.aliasEq q6 q65 q9 Cash.NSARules.nat_one
                                                         have q67 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                         have q68 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
                                                         let q69 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                         have q70 := Tropic.X.NF.scale q6 q9 q65 q69 q69 0 1 0 0 rfl q66 (Tropic.X.NF.one q6) q68
                                                         have q71 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q38 q69
                                                         let q72 := @Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q69 q38
                                                         have q73 := Tropic.X.NF.add q6 q28 q65 (q28 + q65) q38 q69 q72 rfl (Tropic.X.NF.atom q6 q28) q70 q71
                                                         have q74 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q37
                                                         have q75 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
                                                         have q76 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q69 q38
                                                         have q77 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q68 q75 q76
                                                         have q78 := Tropic.X.NF.scale q6 (q28 + q65) q2 q72 q72 0 1 0 0 rfl (@Tropic.Op.aliasEq q6 q2 _ (@Cash.NSARules.nat_add _ _)) q73 q77
                                                         have q79 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q80 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q30 q79 q45
                                                         have q88 := fun (q1 : ¬Scale.Mod G q2) => have q83 := (fun (q27 : ¬Tropic.Cmp q6 q13 q2 q7) => have q59 := (Tropic.X.D.small q6 true q2 true q7 (@Cash.Proof.leaf (NSA.Obj.El q4)
                                                           (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q50) (Tropic.X.NF.atom q6 q7) q27 :); have q62 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q59 q58) q57 q61 :);
                                                           have q81 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q49 q62 q64) q78 q80 :); have q82 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast (courses + 1)) q81 :);
                                                           (Tropic.Step.cmp_z q6 (Scale.v G) q2 q9 q1 q82 :) :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 2 q2 9 rfl rfl) _ _
                                                           (Tropic.spot_intro q6 q12 4 q7 9 rfl rfl) (Classical.byContradiction q83) (Tropic.Step.cmp_z q6 (Scale.v G) q2 q9 q1) q25 :); have q85 := (Tropic.Mag.plus _ _ _ _ q20 _
                                                           (Tropic.Mag.plus _ _ _ _ q26 _ q84) :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q9 9 rfl rfl) _ _
                                                           (Tropic.spot_intro q6 q12 2 q2 9 rfl rfl) q1 q11 _ q85 (@Tropic.checked q6 q12 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q86) :)
                                                         exact Classical.byContradiction q88))
scoped instance : G.Small Jog := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1
                                                       let q2 : (Hy ℝ) := hnatCast skips
                                                       have q3 := @Nat.le_of_ble_eq_true (Nat.succ 509050000) 510000000 rfl
                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                       let q6 := Q 509050000
                                                       let q7 := Tropic.Step.one q5
                                                       have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q7) (@Iff.refl _) (Q_gap q3)
                                                       have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                       let q10 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3
                                                         (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }
                                                       have q11 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q10 0 q7 9 rfl rfl)
                                                       let q12 := Tropic.Mag.join q5 (Scale.v G) q6
                                                       have q13 := Tropic.Mag.rightMark q5 q12 (Scale.v G) q6 (Tropic.Mag.rootMark q5 q12)
                                                       have q14 := Tropic.spot_intro q5 q10 2 (Tropic.Step.cost q5 q6) 9 rfl rfl
                                                       have q15 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q11) _ (Tropic.Mag.marked _ _ _ _ _ q14 q13)
                                                       have q18 := fun (q16 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                                         (Tropic.Step.of_zero q5 q6 true q16)
                                                       let q19 := Tropic.Step.two q5
                                                       have q20 := Tropic.Mag.weak q5 q10 q12 q19 q6 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q10 3 q6 9 rfl rfl) (Tropic.Step.cost q5 q6) (Tropic.Pack.spot (Nat.pow 9 2)) q14
                                                         (Tropic.Step.cost_lb q5 q6) q18 (Tropic.Mag.twoMark q5 q12)
                                                       have q23 := Tropic.spot_intro q5 q10 5 (Tropic.Op.sub q5 q2 q6) 9 rfl rfl
                                                       have q24 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q6) (@QN_cast _))
                                                       have q34 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                       have q37 := fun (q1 : ¬Scale.Mod G q2) => have q29 := (fun (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (QN 509050000)) q27 :);
                                                         (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1 q28 :) :); have q31 := (fun (q21 : ¬Tropic.Cmp q5 q19 q2 q6) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                         (Tropic.spot_intro q5 q10 3 q6 9 rfl rfl) q21 :); have q25 := (Tropic.Lin.plus q5 q10 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q22 (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q23 q24) :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q10 _ q2 _ (@Tropic.Lin.radd q5 q10 _ _
                                                         (@Tropic.spot_intro q5 q10 5 _ 9 rfl rfl) q6 _ (Tropic.spot_intro q5 q10 3 q6 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q10 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q25 :);
                                                         (Tropic.Lin.finish q5 q10 true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q10 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) q26 0 (@Tropic.checked q5 q10 _ 9 rfl rfl) q29 :) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q5 q10 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q10 3 q6 9 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1)
                                                         (Tropic.Mag.twoMark q5 q12) :); have q33 := (Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q20 _ q32) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q5 q10 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q10 1 q2 9 rfl rfl) q1 q9 _ q33 q34 :); have q36 := (Tropic.Mag.joinOut _ _ _ _ q35
                                                         (@Tropic.Mag.forceOut q5 q10 q12 q6 q7 _ (Tropic.spot_intro q5 q10 0 q7 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 4 _ 9 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q5 q10 q12 _ _ _
                                                         (@Tropic.spot_intro q5 q10 4 _ 9 rfl rfl) q7 _ (Tropic.spot_intro q5 q10 0 q7 9 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.leftMark q5 q12 _ q6
                                                         (Tropic.Mag.rootMark q5 q12))) (@Tropic.checked q5 q10 _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q36 :)
                                                       exact Classical.byContradiction q37))
scoped instance : G.Small Throw := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1
                                                         let q2 : (Hy ℝ) := hnatCast breadth
                                                         have q3 := @Nat.le_of_ble_eq_true (Nat.succ 509600000) 510000000 rfl
                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                         let q6 := Q 509600000
                                                         let q7 := Tropic.Step.one q5
                                                         have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q7) (@Iff.refl _) (Q_gap q3)
                                                         have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                         let q10 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3
                                                           (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }
                                                         have q11 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q10 0 q7 9 rfl rfl)
                                                         let q12 := Tropic.Mag.join q5 (Scale.v G) q6
                                                         have q13 := Tropic.Mag.rightMark q5 q12 (Scale.v G) q6 (Tropic.Mag.rootMark q5 q12)
                                                         have q14 := Tropic.spot_intro q5 q10 2 (Tropic.Step.cost q5 q6) 9 rfl rfl
                                                         have q15 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q11) _ (Tropic.Mag.marked _ _ _ _ _ q14 q13)
                                                         have q18 := fun (q16 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                                           (Tropic.Step.of_zero q5 q6 true q16)
                                                         let q19 := Tropic.Step.two q5
                                                         have q20 := Tropic.Mag.weak q5 q10 q12 q19 q6 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q10 3 q6 9 rfl rfl) (Tropic.Step.cost q5 q6) (Tropic.Pack.spot (Nat.pow 9 2)) q14
                                                           (Tropic.Step.cost_lb q5 q6) q18 (Tropic.Mag.twoMark q5 q12)
                                                         have q23 := Tropic.spot_intro q5 q10 5 (Tropic.Op.sub q5 q2 q6) 9 rfl rfl
                                                         have q24 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q6) (@QN_cast _))
                                                         have q34 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                         have q37 := fun (q1 : ¬Scale.Mod G q2) => have q29 := (fun (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (QN 509600000)) q27 :);
                                                           (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1 q28 :) :); have q31 := (fun (q21 : ¬Tropic.Cmp q5 q19 q2 q6) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                           (Tropic.spot_intro q5 q10 3 q6 9 rfl rfl) q21 :); have q25 := (Tropic.Lin.plus q5 q10 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q22 (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q23 q24) :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q10 _ q2 _
                                                           (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 5 _ 9 rfl rfl) q6 _ (Tropic.spot_intro q5 q10 3 q6 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q10 1 q2 9 rfl rfl)
                                                           (@Tropic.Op.subRow q5 q2 q6))) _ q25 :); (Tropic.Lin.finish q5 q10 true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q10 1 q2 9 rfl rfl) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) q26 0 (@Tropic.checked q5 q10 _ 9 rfl rfl) q29 :) :);
                                                           have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q10 3 q6 9 rfl rfl) (Classical.byContradiction q31)
                                                           (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) (Tropic.Mag.twoMark q5 q12) :); have q33 := (Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q20 _ q32) :);
                                                           have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q10 1 q2 9 rfl rfl) q1 q9 _ q33 q34 :);
                                                           have q36 := (Tropic.Mag.joinOut _ _ _ _ q35 (@Tropic.Mag.forceOut q5 q10 q12 q6 q7 _ (Tropic.spot_intro q5 q10 0 q7 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 4 _ 9 rfl rfl) q8 q9 _
                                                           (@Tropic.Mag.weak q5 q10 q12 _ _ _ (@Tropic.spot_intro q5 q10 4 _ 9 rfl rfl) q7 _ (Tropic.spot_intro q5 q10 0 q7 9 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                           (@Tropic.Mag.leftMark q5 q12 _ q6 (Tropic.Mag.rootMark q5 q12))) (@Tropic.checked q5 q10 _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q36 :)
                                                         exact Classical.byContradiction q37))

scoped instance : Testable Level := Fits.test (.of (by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 : (Hy ℝ) := hnatCast (hcard Level)
                                                        let q3 := courses + 1
                                                        let q4 := fixed ℝ
                                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q6 : Tropic.Kit := { K := NSA.Obj.El q4, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                        let q7 : (Hy ℝ) := hnatCast courses
                                                        let q8 : (Hy ℝ) := hnatCast 1
                                                        let q9 := Tropic.Step.one q6
                                                        have q10 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                        have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                                        let q12 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                        have q13 := Tropic.X.NF.scale q6 q9 q8 q12 q12 0 1 0 0 rfl (Tropic.Op.aliasEq q6 q8 q9 Cash.NSARules.nat_one) (Tropic.X.NF.one q6) q11
                                                        let q14 := q7 + q8
                                                        let q15 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                        let q16 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q15
                                                        have q17 := @Cash.Proof.ajs (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q16 q12
                                                        let q18 := @Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q12 q16
                                                        have q19 := Tropic.X.NF.add q6 q7 q8 q14 q16 q12 q18 (@Eq.refl (NSA.Obj.El q4) q14) (Tropic.X.NF.atom q6 q7) q13 q17
                                                        have q20 := @Cash.Proof.epsL (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q15
                                                        have q21 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                                                        have q22 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q12 q16
                                                        have q23 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q11 q21 q22
                                                        have q24 := Tropic.X.NF.scale q6 q14 (hnatCast q3) q18 q18 0 1 0 0 rfl (@Tropic.Op.aliasEq q6 _ _ (@Cash.NSARules.nat_add _ _)) q19 q23
                                                        have q25 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q26 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        let q27 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                        let q28 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q27
                                                        have q29 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q28
                                                        have q30 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q26 q29
                                                        have q31 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q28
                                                        have q32 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q30 q25 q31
                                                        have q33 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 (hnatCast q3)) (Tropic.X.NF.atom q6 q2) q24 q32
                                                        have q34 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 _) (@card_fin_cast q3))
                                                        have q35 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                        have q36 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q37 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q26 q36 q35
                                                        have q38 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q37 q25 q35
                                                        have q39 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q33 q34) q38
                                                        let q40 : (Hy ℝ) := hnatCast (QN 509400000)
                                                        let q41 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q40 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                        let q42 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q41
                                                        have q43 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q42
                                                        have q44 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q26 q43
                                                        have q45 := Tropic.X.NF.sub _ _ _ (hnatCast height - 1) _ _ _ (Tropic.Op.subRow q6 q40 q9) (Tropic.X.NF.atom q6 q40) (Tropic.X.NF.one q6) q44
                                                        have q46 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q47 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q16
                                                        have q48 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        let q49 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q41
                                                        have q50 := @Cash.Proof.left0 (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q49 q16 q42 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) q16 q48 q47
                                                        have q51 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q46 q50 q47
                                                        have q52 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 (hnatCast height - 1)) (Tropic.X.NF.atom q6 q7) q45 q51
                                                        have q53 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q7 _) cast_courses)
                                                        have q54 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q55 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q48 q54 q35
                                                        have q56 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q46 q55 q35
                                                        have q57 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q52 q53) q56
                                                        let q58 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q27
                                                        have q59 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q58
                                                        have q60 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q46 q59
                                                        have q61 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q42
                                                        have q62 := @Cash.Proof.right1 (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q42 (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q15) q16 (@Cash.Proof.z (NSA.Obj.El q4)
                                                          (Tropic.X.NF.setup q6)) q42 q54 q61
                                                        have q63 := @Cash.Proof.aj (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q58 q42
                                                        have q64 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q60 q62 q63
                                                        let q65 := Q 509400000
                                                        let q67 := Tropic.Step.two q6
                                                        let q69 := Slack 692000000
                                                        let q70 := Tropic.Step.zero q6
                                                        have q72 := fun (q68 : Tropic.Good q6 false false q69) => @Iff.mp (0 < q69) (¬Tropic.Good q6 true true q69) (Tropic.Op.ltNot q6 q70 q69) (@And.left _ _ (@Slack_growth _))
                                                          (Tropic.Step.of_zero q6 q69 true q68)
                                                        have q73 := Tropic.Step.cmp_link q6 (Scale.v pound) q69 q9 (@And.right _ _ (@SlackS_cmp _)) q72
                                                        let q74 := Q 509999999
                                                        let q75 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h => q74) fun h => Tropic.Step.cost q6 q74))
                                                                                           (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q69) fun h => q2) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q65) fun h => q65)) }
                                                        have q76 := Tropic.spot_intro q6 q75 2 (Tropic.Step.cost q6 q74) 9 rfl rfl
                                                        have q77 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q67 q65) q74) (Scale.v pound))
                                                        have q78 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q77)
                                                        have q79 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 509999999 rfl
                                                        have q80 := @Iff.mp _ (¬Tropic.Cmp q6 q65 q74 q9) (@Iff.refl _) (Q_gap q79)
                                                        have q81 := Tropic.Mag.weak _ _ _ q67 _ _ (Tropic.spot_intro q6 q75 1 q74 9 rfl rfl) _ _ q76 (Tropic.Step.cost_lb q6 q74) (Tropic.Step.cmp_z _ _ _ _ q80)
                                                          (@Tropic.Mag.leftMark q6 _ q67 q65 (@Tropic.Mag.leftMark q6 _ _ q74 (Tropic.Mag.leftMark _ _ _ _ q77)))
                                                        have q82 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q76 q78) _ q81
                                                        have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q9 9 rfl rfl))) _ q82
                                                        have q84 := @Iff.mp _ (¬Tropic.Cmp q6 q67 q74 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                        have q85 := Tropic.checked q6 q75 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                        have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q75 0 q9 9 rfl rfl) _ _ (Tropic.spot_intro q6 q75 1 q74 9 rfl rfl) q84 q73 _ q83 q85
                                                        have q87 := Tropic.Mag.joinOut _ _ _ _ q86 (@Tropic.Mag.forceOut q6 q75 _ q65 q9 _ (Tropic.spot_intro q6 q75 0 q9 9 rfl rfl) q74 _
                                                          (Tropic.spot_intro q6 q75 1 q74 9 rfl rfl) q80 q73 _ q83 q85)
                                                        have q88 := @Iff.mp _ (¬Tropic.Cmp q6 q74 q69 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                        have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q75 0 q9 9 rfl rfl) _ _ (Tropic.spot_intro q6 q75 3 q69 9 rfl rfl) q88 q73 _ (@Tropic.Mag.weak q6 q75 _ _ q69 _
                                                          (Tropic.spot_intro q6 q75 3 q69 9 rfl rfl) q9 _ (Tropic.spot_intro q6 q75 0 q9 9 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q72 (@Tropic.Mag.rightMark q6 _ _ _ q77))
                                                          (@Tropic.checked q6 q75 _ 9 rfl rfl)
                                                        have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q75 _ _ (@Tropic.Mag.ofOne q6 q75 _ (Tropic.spot_intro q6 q75 0 q9 9 rfl rfl))) _ (@Tropic.Mag.marked q6 q75 _ q65 _
                                                          (@Tropic.spot_intro q6 q75 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ q67 q65 (@Tropic.Mag.leftMark q6 _ _ q74 (Tropic.Mag.leftMark _ _ _ _ q77))))
                                                        have q93 := fun (q91 : Tropic.Good q6 false false q65) => @Iff.mp (0 < q65) (¬Tropic.Good q6 true true q65) (Tropic.Op.ltNot q6 q70 q65) (@And.left _ _ (@Q_large _))
                                                          (Tropic.Step.of_zero q6 q65 true q91)
                                                        have q94 := Tropic.spot_intro q6 q75 5 (Tropic.Step.cost q6 q65) 9 rfl rfl
                                                        have q95 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 _ _ q74 (Tropic.Mag.leftMark _ _ _ _ q77))
                                                        have q96 := Tropic.Mag.weak _ _ _ q67 _ _ (Tropic.spot_intro q6 q75 6 q65 9 rfl rfl) _ _ q94 (Tropic.Step.cost_lb q6 q65) q93 q95
                                                        let q101 := @Cash.Proof.pre (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q65 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q4) (Tropic.X.NF.setup q6))
                                                        let q102 := @Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q101
                                                        have q104 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q105 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q106 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q105 q43
                                                        have q107 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q40 q65) (Tropic.X.NF.atom q6 q40) (Tropic.X.NF.atom q6 q65) q106
                                                        have q108 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q40 q65) (@QN_cast _))
                                                        have q109 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q110 := @Cash.Proof.both (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q101) q42 q102 q49 (@Cash.Proof.z
                                                          (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) q105 q109 q35
                                                        have q111 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q107 q108) q110
                                                        have q112 := @Cash.Proof.azl (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q49
                                                        have q113 := @Cash.Proof.right0 (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q102 q49 (@Cash.Proof.leaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q101) (@Cash.Proof.z
                                                          (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) q49 q105 q112
                                                        have q115 := @Cash.Proof.azr (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q58
                                                        have q116 := @Cash.Proof.left1 (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q58 q42 q49 (@Cash.Proof.z (NSA.Obj.El q4) (Tropic.X.NF.setup q6)) q58 q109 q115
                                                        have q118 := @Cash.Proof.cLeaf (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q122 := fun (q1 : ¬Scale.Mod pound q2) => have q100 := (fun (q66 : Tropic.Cmp q6 q67 q2 q65) => have q97 := (Tropic.Mag.plus _ _ _ _ q96 _ (@Tropic.Mag.weak q6 q75 _ q67 q2 _
                                                          (Tropic.spot_intro q6 q75 4 q2 9 rfl rfl) q65 _ (Tropic.spot_intro q6 q75 6 q65 9 rfl rfl) q66 (@Tropic.Step.cmp_z q6 _ q2 q9 q1) q95) :);
                                                          have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q75 0 q9 9 rfl rfl) _ _ (Tropic.spot_intro q6 q75 4 q2 9 rfl rfl) q1 q73 _ (Tropic.Mag.plus _ _ _ _ q90 _ q97)
                                                          (@Tropic.checked q6 q75 _ 9 rfl rfl) :); have q99 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q89) q98 :); (Tropic.Mag.finish _ _ q99 :) :);
                                                          have q103 := (Tropic.X.D.small q6 true q2 true q65 q102 (Tropic.X.NF.atom q6 q65) q100 :); have q114 := (Tropic.X.D.plus _ _ _ _ _ _
                                                          (Tropic.X.D.negate _ _ _ _ _ q103 q104) q111 q113 :); have q117 := (Tropic.X.D.plus q6 true q2 (@Cash.Proof.node (NSA.Obj.El q4) (Tropic.X.NF.setup q6) q58 q42) q49 q58
                                                          (Tropic.X.D.plus _ _ _ _ _ _ q39 q57 q64) q114 q116 :); have q119 := (Tropic.X.D.doneNeg _ _ _ _ _ q117 (Tropic.X.NF.atom q6 q2) q118 :); have q120 := (Tropic.Step.sign_zero q6 q2
                                                          (Cash.NSARules.nat_nonneg (hcard (HFin q3))) q119 :); (Tropic.Step.cmp_z q6 (Scale.v pound) q2 q9 q1 q120 :)
                                                        exact Classical.byContradiction q122)))
scoped instance : Testable Jog := Fits.test (.of (by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 : (Hy ℝ) := hnatCast (hcard Jog)
                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                      let q6 := Slack 692000000
                                                      let q7 := Tropic.Step.zero q5
                                                      have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Slack_growth _))
                                                        (Tropic.Step.of_zero q5 q6 true q3)
                                                      let q10 := Tropic.Step.one q5
                                                      have q11 := Tropic.Step.cmp_link q5 (Scale.v pound) q6 q10 (@And.right _ _ (@SlackS_cmp _)) q9
                                                      let q12 := Q 509050000
                                                      let q13 := Q 509999999
                                                      let q14 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12)
                                                                                         (Tropic.fork q5 3 (fun h => q12) fun h => q13))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => q6) (Tropic.fork q5 7
                                                        (fun h => Tropic.Op.sub q5 q2 (hnatCast skips)) (Tropic.fork q5 8 (fun h => hnatCast skips) fun h => Tropic.Op.sub q5 (hnatCast skips) q12))) }
                                                      have q15 := Tropic.spot_intro q5 q14 2 (Tropic.Step.cost q5 q12) 11 rfl rfl
                                                      let q16 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) q12) q13
                                                      have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q16)
                                                      have q18 := Tropic.Mag.marked _ _ _ _ _ q15 (Tropic.Mag.rightMark _ _ _ _ q17)
                                                      have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q10 11 rfl rfl))) _ q18
                                                      have q22 := fun (q20 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q7 q12) (@And.left _ _ (@Q_large _))
                                                        (Tropic.Step.of_zero q5 q12 true q20)
                                                      let q23 := Tropic.Step.two q5
                                                      have q24 := Tropic.Mag.weak q5 q14 q16 q23 q12 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q14 3 q12 11 rfl rfl) (Tropic.Step.cost q5 q12) (Tropic.Pack.spot
                                                        (Nat.pow 11 2)) q15 (Tropic.Step.cost_lb q5 q12) q22 (Tropic.Mag.twoMark q5 q16)
                                                      have q26 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 7 _ 11 rfl rfl) _ _
                                                        (@Tropic.spot_intro q5 q14 8 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) _ (@Tropic.Lin.radd q5 q14 _ _
                                                        (@Tropic.spot_intro q5 q14 9 _ 11 rfl rfl) q12 _ (Tropic.spot_intro q5 q14 3 q12 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 8 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q12)))
                                                      have q27 := Tropic.spot_intro q5 q14 7 (Tropic.Op.sub q5 q2 (hnatCast skips)) 11 rfl rfl
                                                      have q28 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@card_fin_cast _))
                                                      have q29 := Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q27 q28)
                                                      have q31 := Tropic.spot_intro q5 q14 9 (Tropic.Op.sub q5 (hnatCast skips) q12) 11 rfl rfl
                                                      have q32 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q12) (@QN_cast _))
                                                      have q42 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                      have q44 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 0 q10 11 rfl rfl)
                                                      have q45 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q14 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 q16 _ q13 (Tropic.Mag.rootMark q5 q16))
                                                      have q46 := @Nat.le_of_ble_eq_true (Nat.succ 509050000) 509999999 rfl
                                                      have q47 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q13 q10) (@Iff.refl _) (Q_gap q46)
                                                      have q48 := Tropic.spot_intro q5 q14 5 (Tropic.Step.cost q5 q13) 11 rfl rfl
                                                      have q49 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q14 4 q13 11 rfl rfl) _ _ q48 (Tropic.Step.cost_lb q5 q13) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q5 q16)
                                                      have q50 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q44) _ (Tropic.Mag.plus _ _ _ _ q45 _ q49)
                                                      have q51 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
                                                      have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q13 11 rfl rfl) q47 q11 _ q50 q51
                                                      have q53 := @Iff.mp _ (¬Tropic.Cmp q5 q13 q6 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                      have q54 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 6 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q10 11 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q9
                                                        (Tropic.Mag.leftMark _ _ _ _ q17)
                                                      have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 6 q6 11 rfl rfl) q53 q11 _ q54 (@Tropic.checked q5 q14 _ 11 rfl rfl)
                                                      have q57 := fun (q1 : ¬Scale.Mod pound q2) => have q37 := (fun (q34 : Tropic.Good q5 true true q2) => have q35 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard
                                                        (HFin skips))) q34 :); (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1 q35 :) :); have q39 := (fun (q25 : ¬Tropic.Cmp q5 q23 q2 q12) =>
                                                        have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 3 q12 11 rfl rfl) q25 :); have q33 := (Tropic.Lin.plus q5 q14 true q2 (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 11 3))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q31 q32) :); (Tropic.Lin.finish q5 q14 true q2 true (Tropic.Pack.spot
                                                        (Nat.pow 11 1)) (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7))
                                                        (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot
                                                        (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q33) 0 (@Tropic.checked q5 q14 _ 11 rfl rfl) q37 :) :);
                                                        have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q12 11 rfl rfl) (Classical.byContradiction q39)
                                                        (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) (Tropic.Mag.twoMark q5 q16) :); have q41 := (Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q24 _ q40) :);
                                                        have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q1 q11 _ q41 q42 :);
                                                        have q56 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q52) q55 :); (Tropic.Mag.finish _ _ q56 :)
                                                      exact Classical.byContradiction q57)))
scoped instance : Testable Throw := Fits.test (.of (by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 : (Hy ℝ) := hnatCast (hcard Throw)
                                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                        let q6 := Slack 692000000
                                                        let q7 := Tropic.Step.zero q5
                                                        have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Slack_growth _))
                                                          (Tropic.Step.of_zero q5 q6 true q3)
                                                        let q10 := Tropic.Step.one q5
                                                        have q11 := Tropic.Step.cmp_link q5 (Scale.v pound) q6 q10 (@And.right _ _ (@SlackS_cmp _)) q9
                                                        let q12 := Q 509600000
                                                        let q13 := Q 509999999
                                                        let q14 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                           Tropic.Step.cost q5 q12) (Tropic.fork q5 3 (fun h => q12) fun h => q13))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13)
                                                          fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q2 (hnatCast breadth)) (Tropic.fork q5 8 (fun h => hnatCast breadth) fun h => Tropic.Op.sub q5 (hnatCast breadth) q12))) }
                                                        have q15 := Tropic.spot_intro q5 q14 2 (Tropic.Step.cost q5 q12) 11 rfl rfl
                                                        let q16 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) q12) q13
                                                        have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q16)
                                                        have q18 := Tropic.Mag.marked _ _ _ _ _ q15 (Tropic.Mag.rightMark _ _ _ _ q17)
                                                        have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q10 11 rfl rfl))) _ q18
                                                        have q22 := fun (q20 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q7 q12) (@And.left _ _ (@Q_large _))
                                                          (Tropic.Step.of_zero q5 q12 true q20)
                                                        let q23 := Tropic.Step.two q5
                                                        have q24 := Tropic.Mag.weak q5 q14 q16 q23 q12 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q14 3 q12 11 rfl rfl) (Tropic.Step.cost q5 q12) (Tropic.Pack.spot
                                                          (Nat.pow 11 2)) q15 (Tropic.Step.cost_lb q5 q12) q22 (Tropic.Mag.twoMark q5 q16)
                                                        have q26 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 7 _ 11 rfl rfl) _ _
                                                          (@Tropic.spot_intro q5 q14 8 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) _ (@Tropic.Lin.radd q5 q14 _ _
                                                          (@Tropic.spot_intro q5 q14 9 _ 11 rfl rfl) q12 _ (Tropic.spot_intro q5 q14 3 q12 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 8 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q12)))
                                                        have q27 := Tropic.spot_intro q5 q14 7 (Tropic.Op.sub q5 q2 (hnatCast breadth)) 11 rfl rfl
                                                        have q28 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@card_fin_cast _))
                                                        have q29 := Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q27 q28)
                                                        have q31 := Tropic.spot_intro q5 q14 9 (Tropic.Op.sub q5 (hnatCast breadth) q12) 11 rfl rfl
                                                        have q32 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q12) (@QN_cast _))
                                                        have q42 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                        have q44 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 0 q10 11 rfl rfl)
                                                        have q45 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q14 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 q16 _ q13 (Tropic.Mag.rootMark q5 q16))
                                                        have q46 := @Nat.le_of_ble_eq_true (Nat.succ 509600000) 509999999 rfl
                                                        have q47 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q13 q10) (@Iff.refl _) (Q_gap q46)
                                                        have q48 := Tropic.spot_intro q5 q14 5 (Tropic.Step.cost q5 q13) 11 rfl rfl
                                                        have q49 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q14 4 q13 11 rfl rfl) _ _ q48 (Tropic.Step.cost_lb q5 q13) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q5 q16)
                                                        have q50 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q44) _ (Tropic.Mag.plus _ _ _ _ q45 _ q49)
                                                        have q51 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
                                                        have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q13 11 rfl rfl) q47 q11 _ q50 q51
                                                        have q53 := @Iff.mp _ (¬Tropic.Cmp q5 q13 q6 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                        have q54 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 6 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q10 11 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q9
                                                          (Tropic.Mag.leftMark _ _ _ _ q17)
                                                        have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 6 q6 11 rfl rfl) q53 q11 _ q54
                                                          (@Tropic.checked q5 q14 _ 11 rfl rfl)
                                                        have q57 := fun (q1 : ¬Scale.Mod pound q2) => have q37 := (fun (q34 : Tropic.Good q5 true true q2) => have q35 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard
                                                          (HFin breadth))) q34 :); (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1 q35 :) :); have q39 := (fun (q25 : ¬Tropic.Cmp q5 q23 q2 q12) =>
                                                          have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 3 q12 11 rfl rfl) q25 :); have q33 := (Tropic.Lin.plus q5 q14 true q2 (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 11 3))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q31 q32) :); (Tropic.Lin.finish q5 q14 true q2 true
                                                          (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q33) 0
                                                          (@Tropic.checked q5 q14 _ 11 rfl rfl) q37 :) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q12 11 rfl rfl)
                                                          (Classical.byContradiction q39) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) (Tropic.Mag.twoMark q5 q16) :); have q41 := (Tropic.Mag.plus _ _ _ _ q19 _
                                                          (Tropic.Mag.plus _ _ _ _ q24 _ q40) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q10 11 rfl rfl) _ _
                                                          (Tropic.spot_intro q5 q14 1 q2 11 rfl rfl) q1 q11 _ q41 q42 :); have q56 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q52) q55 :); (Tropic.Mag.finish _ _ q56 :)
                                                        exact Classical.byContradiction q57)))

set_option maxHeartbeats 4000000 in
abbrev bins : Bins G where
  n := courses
  k := breadth
  a := -depth
  h := tread
  mn := by (set_option backward.isDefEq.respectTransparency false in
            rename_i qi1
            let q2 : (Hy ℝ) := hnatCast courses
            have q3 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 510000000 rfl
            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
            let q6 := Q 509400000
            let q7 := Tropic.Step.one q5
            have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q7) (@Iff.refl _) (Q_gap q3)
            have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
            let q10 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q6) fun h => q6)) (Tropic.fork q5 5
              (Tropic.fork q5 4 (fun h => Q 510000000) fun h => hnatCast height - 1) (Tropic.fork q5 6 (fun h => hnatCast height) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q2 (hnatCast height - 1)) fun h => Tropic.Op.sub q5
              (hnatCast height) q6))) }
            have q11 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q10 0 q7 15 rfl rfl)
            let q12 := Tropic.Mag.join q5 (Scale.v G) q6
            have q13 := Tropic.Mag.rightMark q5 q12 (Scale.v G) q6 (Tropic.Mag.rootMark q5 q12)
            have q14 := Tropic.spot_intro q5 q10 2 (Tropic.Step.cost q5 q6) 15 rfl rfl
            have q15 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q11) _ (Tropic.Mag.marked _ _ _ _ _ q14 q13)
            have q18 := fun (q16 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q16)
            let q19 := Tropic.Step.two q5
            have q20 := Tropic.Mag.weak q5 q10 q12 q19 q6 (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q10 3 q6 15 rfl rfl) (Tropic.Step.cost q5 q6) (Tropic.Pack.spot (Nat.pow 15 2)) q14 (Tropic.Step.cost_lb q5 q6) q18
              (Tropic.Mag.twoMark q5 q12)
            have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 5 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q5 q10 0 q7 15 rfl rfl) _ _
              (@Tropic.spot_intro q5 q10 6 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q7))) _ (@Tropic.Lin.rzPlus q5 q10 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 7 _ 15 rfl rfl) _ _
              (@Tropic.spot_intro q5 q10 5 _ 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q10 1 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 8 _ 15 rfl rfl) q6 _
              (Tropic.spot_intro q5 q10 3 q6 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 6 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q6)))
            have q25 := fun (q23 : ¬Tropic.Good q5 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q23)
            have q26 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q10 0 q7 15 rfl rfl) (Classical.byContradiction q25)
            have q27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q22) (Tropic.Pack.spot (Nat.pow 15 0)) q26
            have q28 := Tropic.spot_intro q5 q10 7 (Tropic.Op.sub q5 q2 (hnatCast height - 1)) 15 rfl rfl
            have q29 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) cast_courses)
            have q31 := Tropic.spot_intro q5 q10 8 (Tropic.Op.sub q5 (hnatCast height) q6) 15 rfl rfl
            have q32 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q6) (@QN_cast _))
            have q42 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) 15 rfl rfl
            have q45 := fun (q1 : ¬Scale.Mod G q2) => have q37 := (fun (q35 : Tropic.Good q5 true true q2) => have q36 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast courses) q35 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1 q36 :) :);
              have q39 := (fun (q21 : ¬Tropic.Cmp q5 q19 q2 q6) => have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q10 3 q6 15 rfl rfl) q21 :); have q33 := (Tropic.Lin.plus q5 q10 true q2 (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 15 3))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q31 q32) :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 15 7))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q28 q29) _ q33 :); (Tropic.Lin.finish q5 q10 true q2 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q10 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))
              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q34) 0 (@Tropic.checked q5 q10 _ 15 rfl rfl) q37 :) :);
              have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q10 3 q6 15 rfl rfl) (Classical.byContradiction q39) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1)
              (Tropic.Mag.twoMark q5 q12) :); have q41 := (Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q20 _ q40) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 0 q7 15 rfl rfl) _ _
              (Tropic.spot_intro q5 q10 1 q2 15 rfl rfl) q1 q9 _ q41 q42 :); have q44 := (Tropic.Mag.joinOut _ _ _ _ q43 (@Tropic.Mag.forceOut q5 q10 q12 q6 q7 _ (Tropic.spot_intro q5 q10 0 q7 15 rfl rfl) _ _
              (@Tropic.spot_intro q5 q10 4 _ 15 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q5 q10 q12 _ _ _ (@Tropic.spot_intro q5 q10 4 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q5 q10 0 q7 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
              (@Tropic.Mag.leftMark q5 q12 _ q6 (Tropic.Mag.rootMark q5 q12))) (@Tropic.checked q5 q10 _ 15 rfl rfl)) :); (Tropic.Mag.finish _ _ q44 :)
            exact Classical.byContradiction q45)
  mk' := by (set_option backward.isDefEq.respectTransparency false in
             rename_i qi1
             let q2 : (Hy ℝ) := hnatCast breadth
             have q3 := @Nat.le_of_ble_eq_true (Nat.succ 509600000) 510000000 rfl
             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
             let q6 := Q 509600000
             let q7 := Tropic.Step.one q5
             have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q7) (@Iff.refl _) (Q_gap q3)
             have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
             let q10 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h =>
               Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }
             have q11 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q10 0 q7 9 rfl rfl)
             let q12 := Tropic.Mag.join q5 (Scale.v G) q6
             have q13 := Tropic.Mag.rightMark q5 q12 (Scale.v G) q6 (Tropic.Mag.rootMark q5 q12)
             have q14 := Tropic.spot_intro q5 q10 2 (Tropic.Step.cost q5 q6) 9 rfl rfl
             have q15 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q11) _ (Tropic.Mag.marked _ _ _ _ _ q14 q13)
             have q18 := fun (q16 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q16)
             let q19 := Tropic.Step.two q5
             have q20 := Tropic.Mag.weak q5 q10 q12 q19 q6 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q10 3 q6 9 rfl rfl) (Tropic.Step.cost q5 q6) (Tropic.Pack.spot (Nat.pow 9 2)) q14 (Tropic.Step.cost_lb q5 q6) q18
               (Tropic.Mag.twoMark q5 q12)
             have q23 := Tropic.spot_intro q5 q10 5 (Tropic.Op.sub q5 q2 q6) 9 rfl rfl
             have q24 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q6) (@QN_cast _))
             have q34 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
             have q37 := fun (q1 : ¬Scale.Mod G q2) => have q29 := (fun (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (QN 509600000)) q27 :); (Tropic.Step.cmp_z q5
               (Scale.v G) q2 q7 q1 q28 :) :); have q31 := (fun (q21 : ¬Tropic.Cmp q5 q19 q2 q6) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q10 3 q6 9 rfl rfl) q21 :);
               have q25 := (Tropic.Lin.plus q5 q10 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q23 q24) :);
               have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q10 _ q2 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 5 _ 9 rfl rfl) q6 _ (Tropic.spot_intro q5 q10 3 q6 9 rfl rfl) q2 _
               (Tropic.spot_intro q5 q10 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q25 :); (Tropic.Lin.finish q5 q10 true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q10 1 q2 9 rfl rfl) (Tropic.Pack.plus
               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) q26 0 (@Tropic.checked q5 q10 _ 9 rfl rfl) q29 :) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 1 q2 9 rfl rfl) _ _
               (Tropic.spot_intro q5 q10 3 q6 9 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) (Tropic.Mag.twoMark q5 q12) :); have q33 := (Tropic.Mag.plus _ _ _ _ q15 _
               (Tropic.Mag.plus _ _ _ _ q20 _ q32) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q10 1 q2 9 rfl rfl) q1 q9 _ q33 q34 :);
               have q36 := (Tropic.Mag.joinOut _ _ _ _ q35 (@Tropic.Mag.forceOut q5 q10 q12 q6 q7 _ (Tropic.spot_intro q5 q10 0 q7 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 4 _ 9 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q5 q10 q12 _ _ _
               (@Tropic.spot_intro q5 q10 4 _ 9 rfl rfl) q7 _ (Tropic.spot_intro q5 q10 0 q7 9 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.leftMark q5 q12 _ q6 (Tropic.Mag.rootMark q5 q12)))
               (@Tropic.checked q5 q10 _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q36 :)
             exact Classical.byContradiction q37)
  ma := by (set_option backward.isDefEq.respectTransparency false in
            rename_i qi1
            let q2 := -depth
            have q3 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 510000000 rfl
            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
            let q6 := Q 509400000
            let q7 := Tropic.Step.one q5
            have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q7) (@Iff.refl _) (Q_gap q3)
            have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
            let q10 := Q 509200000
            let q11 := q10⁻¹
            let q12 : (Hy ℝ) := hnatCast courses
            let q13 := q12 * tread
            have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
            let q15 := Tropic.Step.zero q5
            let q16 := Tropic.Op.inv q5 2
            let q17 := Tropic.Op.sub q5 (hnatCast height) q6
            let q18 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q2) (Tropic.fork q5 2 (fun h => q10) fun h => q11)) (Tropic.fork q5 5
                                               (Tropic.fork q5 4 (fun h => q12) fun h => q13) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 q6) fun h => q6))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Q 510000000)
              fun h => q13 / 2) (Tropic.fork q5 10 (fun h => q15) fun h => q16)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => hnatCast height - 1) fun h => hnatCast height) (Tropic.fork q5 14 (fun h => Tropic.Op.sub q5 q12
              (hnatCast height - 1)) fun h => q17))) }
            have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 0 q7 19 rfl rfl)
            let q20 := Tropic.Mag.join q5 (Scale.v G) q6
            have q21 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q19) 2
            have q26 := fun (q22 : Tropic.Good q5 false false q10) => have q23 := (Iff.mpr (Tropic.Step.inv_good q5 q10 q11 rfl false false) q22 :); have q24 := (Iff.mp (Tropic.Step.inv_good q5 q10 q11 rfl true true)
              (Tropic.Step.of_zero q5 q11 true q23) :); (@Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q15 q10) (@And.left _ _ (@Q_large _)) q24 :)
            have q27 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q18 2 q10 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q11 19 rfl rfl) rfl q26
            have q28 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q27)
            let q30 := Tropic.Step.two q5
            have q31 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q5 q18 9 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 5 q13 19 rfl rfl) _ _ (@Tropic.Op.scaleMul q5 q16 q13 _ 2 1 (@Tropic.Op.flipMul q5 q13 q16 _
              (@Tropic.Op.divRow q5 q13 _)) (@Tropic.Op.scaleInv q5 _ 0 1 (@Tropic.Op.castRow q5 2)))
            have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) _ (@Tropic.Lin.rzTimes q5 q18 _ (@Tropic.Lin.radd q5 q18 q2 _ (Tropic.spot_intro q5 q18 1 q2 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 9 _ 19 rfl rfl) q15 _
              (@Tropic.spot_intro q5 q18 10 q15 19 rfl rfl) (@Tropic.Op.negRow q5 _)) 2)
            have q33 := Tropic.Lin.ofGood _ _ false q2 false _ _ (Tropic.spot_intro q5 q18 10 q15 19 rfl rfl) rfl
            have q34 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 10)) q33 2
            have q42 := Tropic.Mag.strong _ _ q20 _ _ _ (Tropic.spot_intro q5 q18 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 q10 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q9
            have q45 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q20)
            have q46 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q18 6 _ 19 rfl rfl) q45
            have q47 := @Nat.le_of_ble_eq_true (Nat.succ 509200000) 509400000 rfl
            have q48 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q6 q7) (@Iff.refl _) (Q_gap q47)
            have q49 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q18 7 q6 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 6 _ 19 rfl rfl) (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q48) (Tropic.Mag.twoMark q5 q20)
            have q52 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
            have q53 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q18 11 q16 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q7 19 rfl rfl) _ _ q52
            have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q53) _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 12 _ 19 rfl rfl) q7 _ (Tropic.spot_intro q5 q18 0 q7 19 rfl rfl) _ _
              (@Tropic.spot_intro q5 q18 13 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q7)))
            have q55 := Tropic.Lin.rzPlus _ _ _ q54 _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 14 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 12 _ 19 rfl rfl) q12 _
              (Tropic.spot_intro q5 q18 4 q12 19 rfl rfl) (@Tropic.Op.subRow q5 q12 _)) _ (@Tropic.Lin.radd q5 q18 q17 _ (@Tropic.spot_intro q5 q18 15 q17 19 rfl rfl) q6 _ (Tropic.spot_intro q5 q18 7 q6 19 rfl rfl) _ _
              (@Tropic.spot_intro q5 q18 13 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ q6)))
            have q58 := fun (q56 : ¬Tropic.Good q5 true false q16) => Tropic.Op.scalePos _ _ _ _ q52 (Tropic.Step.sign_cover _ _ q56)
            have q59 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q18 11 q16 19 rfl rfl) (Classical.byContradiction q58)
            have q60 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 11)) q59 2
            have q61 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q55) _ q60
            have q62 := Tropic.spot_intro q5 q18 14 (Tropic.Op.sub q5 q12 (hnatCast height - 1)) 19 rfl rfl
            have q63 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q12 _) cast_courses)
            have q65 := @Iff.mp _ (Tropic.Good q5 false false q17) (Tropic.Op.eqSub q5 (hnatCast height) q6) (QN_cast 509400000)
            have q66 := Tropic.Lin.ofGood q5 q18 true q12 true q17 (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.spot_intro q5 q18 15 q17 19 rfl rfl) (Tropic.Step.of_zero _ _ true q65)
            have q80 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
              (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 19 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 19 4)))))))) 19 rfl rfl
            have q83 := fun (q1 : ¬Scale.Mod G q2) => have q39 := (fun (q29 : ¬Tropic.Cmp q5 q30 q2 q13) => have q35 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q18 5 q13 19 rfl rfl) q29 :);
              have q36 := (Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q32) _ q36 :);
              (Tropic.Lin.finish q5 q18 false q2 false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q18 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
              (Nat.pow 19 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 9)))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 10)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) q37 1
              (@Tropic.checked q5 q18 _ 19 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) :) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) :);
              have q41 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q18 4 q12 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q11 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 5 q13 19 rfl rfl) rfl q40 :); have q43 := (Tropic.Mag.plus _ _ _ _
              (Tropic.Mag.ofUnit _ _ q20 _ q41) _ q42 :); have q44 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q21 _ q28) _ q43 :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q2 19 rfl rfl) _ _
              (Tropic.spot_intro q5 q18 5 q13 19 rfl rfl) (Classical.byContradiction q39) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) (Tropic.Mag.twoMark q5 q20) :); have q72 := (fun (q69 : Tropic.Good q5 true true q12) =>
              have q70 := (Tropic.Step.sign_zero q5 q12 (trop_hnatCast courses) q69 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1)
              (Tropic.Step.prod_left q5 q12 q11 q13 rfl q70) :) :); have q74 := (fun (q51 : ¬Tropic.Cmp q5 q30 q12 q6) => have q64 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q18 7 q6 19 rfl rfl) q51 :);
              have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q62 q63) _ q67 :); (Tropic.Lin.finish q5 q18 true q12 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q5 q18 4 q12 19 rfl rfl) (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 11)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1))))
              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15))
              (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 11)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))
              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15)))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q68) 0 (@Tropic.checked q5 q18 _ 19 rfl rfl) q72 :) :);
              have q77 := (fun (q75 : Tropic.Good q5 false false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) (Tropic.Step.prod_left q5 q12 q11 q13 rfl q75) :);
              have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 4 q12 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 7 q6 19 rfl rfl) (Classical.byContradiction q74) q77 (Tropic.Mag.twoMark q5 q20) :);
              have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q46 _ q49) _ (Tropic.Mag.plus _ _ _ _ q50 _ q78) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q7 19 rfl rfl) _ _
              (Tropic.spot_intro q5 q18 1 q2 19 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q44 _ q79) q80 :); have q82 := (Tropic.Mag.joinOut _ _ _ _ q81 (@Tropic.Mag.forceOut q5 q18 q20 q6 q7 _ (Tropic.spot_intro q5 q18 0 q7 19 rfl rfl) _ _
              (@Tropic.spot_intro q5 q18 8 _ 19 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q5 q18 q20 _ _ _ (@Tropic.spot_intro q5 q18 8 _ 19 rfl rfl) q7 _ (Tropic.spot_intro q5 q18 0 q7 19 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
              (@Tropic.Mag.leftMark q5 q20 _ q6 (Tropic.Mag.rootMark q5 q20))) (@Tropic.checked q5 q18 _ 19 rfl rfl)) :); (Tropic.Mag.finish _ _ q82 :)
            exact Classical.byContradiction q83)
  mh := by (set_option backward.isDefEq.respectTransparency false in
            rename_i qi1
            have q2 := @Nat.le_of_ble_eq_true (Nat.succ 509200000) 510000000 rfl
            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
            let q5 := Q 509200000
            have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
            have q7 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) (Tropic.Step.one q4) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6)
            have q8 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q5⁻¹) fun h => q5) }) 0 (Tropic.Step.one q4) 9 rfl rfl
            have q9 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q8)
            have q11 := Tropic.Step.inv_good q4 q5 (q5⁻¹) rfl false false
            have q15 := fun (q10 : Tropic.Good q4 false false q5) => have q12 := (Tropic.Step.of_zero q4 (q5⁻¹) true (Iff.mpr q11 q10) :); have q13 := (Iff.mp (Tropic.Step.inv_good q4 q5 (q5⁻¹) rfl true true) q12 :);
              (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) q13 :)
            have q16 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q5⁻¹) fun h => q5) }) 2 q5 9 rfl rfl
            have q17 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q5⁻¹) fun h => q5) }) 1 (q5⁻¹) 9 rfl rfl
            have q18 := Tropic.Mag.ofInv _ _ _ _ q16 _ _ q17 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q5⁻¹)) q15
            have q19 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q18)
            have q20 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q8 _ _ q16 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q7
            have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q9 2) _ (Tropic.Mag.plus _ _ _ _ q19 _ q20)
            have q22 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q5⁻¹) fun h => q5) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
              (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
            have q24 := fun (q1 : ¬Scale.Mod G tread) => have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q17 q1 q7 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
            exact Classical.byContradiction q24)
  pos := by (set_option backward.isDefEq.respectTransparency false in
             let q2 := fixed ℝ
             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q4 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
             let q5 := Tropic.Step.zero q4
             let q6 := Q 509600000
             let q7 : (Hy ℝ) := hnatCast (QN 509600000)
             have q11 := Tropic.Op.aliasEq q4 (hnatCast 0) q5 Cash.NSARules.nat_zero
             have q12 := @Cash.Proof.mzr (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4)))
             have q13 := Tropic.X.NF.scale q4 q5 (hnatCast 0) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) 0 1 0 0 rfl q11 rfl q12
             let q14 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))
             let q15 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q14
             have q16 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q15
             have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q7 (hnatCast 0)) (Tropic.X.NF.atom q4 q7) q13 q16
             have q19 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q21 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q24 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q25 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q15
             have q26 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps
               (NSA.Obj.El q2) (Tropic.X.NF.setup q4)))) q15 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
               (Tropic.X.NF.setup q4)))) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) q15 q24 q25
             have q27 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q7 q6) (Tropic.X.NF.atom q4 q7) (Tropic.X.NF.atom q4 q6) q26
             have q28 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q7 q6) (@QN_cast _))
             have q29 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps
               (NSA.Obj.El q2) (Tropic.X.NF.setup q4))))
             have q30 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q21 q29
             have q34 := fun (q1 : ¬0 < breadth) => have q10 := (fun (q8 : ¬Tropic.Good q4 true true (Tropic.Op.sub q4 q7 (hnatCast 0))) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.strict q4 _ _ _ _) q8) :);
               have q18 := (Tropic.X.D.good _ _ q7 _ _ _ q17 (Classical.byContradiction q10) :); have q20 := (Tropic.X.D.negate q4 true q7 q15 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q14) q18 q19 :);
               have q22 := (Tropic.X.D.doneNeg q4 true q7 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q14) q15 q20 (Tropic.X.NF.atom q4 q7) q21 :); have q23 := (Tropic.X.D.good q4 true q6 true q7 q15
               (Tropic.X.NF.atom q4 q7) q22 :); have q31 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q23 q19) (Tropic.X.D.good _ _ q6 _ _ _ q27 q28) q30 :); have q32 := (Tropic.X.D.doneNeg _ _ _ _ _ q31
               (Tropic.X.NF.atom q4 q6) q24 :); (@Iff.mp (0 < q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 q5 q6) (@And.left _ _ (@Q_large _)) q32 :)
             exact Classical.byContradiction q34)
  nn := by (set_option backward.isDefEq.respectTransparency false in
            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
            let q5 := Q 509200000
            have q7 := fun (q2 : ¬Tropic.Good q4 true false q5⁻¹) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
              (@Tropic.Step.inv_good q4 q5 _ rfl _ _) (@Tropic.Step.sign_cover q4 _ q2))
            have q8 := fun (q1 : ¬0 ≤ tread) => q1 (Classical.byContradiction q7)
            exact Classical.byContradiction q8)

theorem right_edge : (bins G).b = depth := by simp only [Bins.b,depth]; ring
theorem ht : (bins G).ht = G.res tread := rfl
theorem err :
    (bins G).err = G.res (tread / breadth) := rfl

abbrev countR := G.res height

variable {G} {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]

set_option maxHeartbeats 4000000 in
/-- Pay for all layers. -/
theorem pay_layers (f : Samples T → G.R) (l : Legal f) :
    countR G * ravg f =
      ravg (fun t => ravg (fun i : Throw => Scale.sum (fun j : Level =>
        ravg (fun k : Jog => f (ipair t (ipair i (ipair j k))))))) := by
  rw [ravg_prod l]
  (suffices q0 : ∀ (i : NSA.Obj.El T), (countR G * ravg fun j => f (ipair i j)) = ravg fun i_1 => Scale.sum fun j => ravg fun k => f (ipair i (ipair i_1 (ipair j k))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q4 : (Space.{1}) := internalSpace Dyn
      have q7 := @testable_prod _ _ instTestableLevel instTestableJog
      have q11 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
      have q12 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q11
      have q16 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
      have q17 := @instNonemptyElProdObj _ _ instNonemptyElThrow q16
      have q27 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q28 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) Rain
      let q34 := Space.witness q4
      have q36 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El T) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Rain q1 :); have q8 := (fun (q6 : NSA.Obj.El q1.obj) =>
        @testable_prod _ _ instTestableThrow q7 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q5) q8 (plot_proof q8) :); have q13 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => q12) :);
        have q14 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : NSA.Obj.El q1.obj) => q12) q13 :); have q18 := (plot_proof (fun (q15 : NSA.Obj.El q1.obj) => q17) :); have q19 := (@Plot.app _ _ _ _ _ _ _ _ q14 (fun (q15 : NSA.Obj.El q1.obj) =>
        q17) q18 :); have q33 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q1.obj)) (q22 : NSA.Obj.El q20.obj → NSA.Obj.El Rain) (q23 : Plot q22) => have q26 := (fun (q24 : NSA.Obj.El q20.obj) => @ipair._proof_1 T Rain (q2
        (ieval q21 q24)) (q22 q24) :); have q29 := (Plot.app (@legal_ieval_const q20.obj q1.obj q21 q20) (plot_id q20) :); have q30 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q27 q28 q20) (Plot.app
        (Plot.asLegal q3 q20) q29) :); have q31 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q30 q23 :); (@Plot.app _ _ _ _ _ _ _ _ (l q20) (fun i => ipair (q2 (ieval q21 i)) (q22 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q26 q31) :) :);
        have q35 := (@plot_fun q1 (fun i => NSA.Obj.El Rain) (fun i x => Scale.R G) q4 q34 (fun i => instLawElInternalSpaceDyn Rain) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => f (ipair (q2 i) j)) q33 :);
        (Plot.app q19 q35 :)
      have q37 := @legal_fun (NSA.Obj.El T) (fun x => Scale.R G) q4 q34 (instLawElInternalSpaceDyn T) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => f (ipair i j)) q36
      let q38 := HDist.measure (HDist.unif T)
      have q39 := @HMeasure.slim_of_testable _ q38 qi3
      have q40 := @instModMassMeasure T G (HDist.unif T)
      have q41 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El T) ravg (instSummatorRElReval q38) (fun i => ravg fun j => f (ipair i j)) q37
      have q105 := instHFiniteHFin skips
      have q108 := @instSmallLevel _ qi1
      have q110 := fun (q42 : Probe) (q43 : NSA.Obj.El q42.obj → NSA.Obj.El T) (q44 : Plot q43) => have q45 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Throw q42 :); have q47 := (fun (q46 : NSA.Obj.El q42.obj) =>
        instTestableThrow :); have q48 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q42) q45) q47 (plot_proof q47) :); have q50 := (fun (q49 : NSA.Obj.El q42.obj) => instHFiniteHFin breadth :);
        have q51 := (@Plot.app _ _ _ _ _ _ _ _ q48 q50 (plot_proof q50) :); have q53 := (fun (q52 : NSA.Obj.El q42.obj) => instNonemptyElThrow :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ q51 q53 (plot_proof q53) :); have q107 := (fun
        (q55 : Probe) (q56 : NSA.Obj.El (Arr q55.obj q42.obj)) (q57 : NSA.Obj.El q55.obj → NSA.Obj.El Throw) (q58 : Plot q57) => have q59 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Level q55 :); have q61 := (fun
        (q60 : NSA.Obj.El q55.obj) => @instSmallLevel _ qi1 :); have q62 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G q55) q59) q61 (plot_proof q61) :); have q104 := (fun (q63 : Probe) (q64 : NSA.Obj.El
        (Arr q63.obj q55.obj)) (q65 : NSA.Obj.El q63.obj → NSA.Obj.El Level) (q66 : Plot q65) => have q67 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Jog q63 :); have q69 := (fun (q68 : NSA.Obj.El q63.obj) =>
        instTestableJog :); have q70 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q63) q67) q69 (plot_proof q69) :); have q72 := (fun (q71 : NSA.Obj.El q63.obj) => instHFiniteHFin skips :);
        have q73 := (@Plot.app _ _ _ _ _ _ _ _ q70 q72 (plot_proof q72) :); have q75 := (fun (q74 : NSA.Obj.El q63.obj) => instNonemptyElJog :); have q76 := (@Plot.app _ _ _ _ _ _ _ _ q73 q75 (plot_proof q75) :); have q102 := (fun
        (q77 : Probe) (q78 : NSA.Obj.El (Arr q77.obj q63.obj)) (q79 : NSA.Obj.El q77.obj → NSA.Obj.El Jog) (q80 : Plot q79) => have q83 := (fun (q81 : NSA.Obj.El q77.obj) => @ipair._proof_1 T Rain (q43 (ieval q56 (ieval q64
        (ieval q78 q81)))) (ipair (q57 (ieval q64 (ieval q78 q81))) (ipair (q65 (ieval q78 q81)) (q79 q81))) :); have q84 := (Plot.app (@legal_ieval_const q77.obj q63.obj q78 q77) (plot_id q77) :); have q85 := (Plot.app
        (@legal_ieval_const q63.obj q55.obj q64 q77) q84 :); have q86 := (Plot.app (@legal_ieval_const q55.obj q42.obj q56 q77) q85 :); have q87 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q27 q28 q77) (Plot.app
        (Plot.asLegal q44 q77) q86) :); have q90 := (fun (q88 : NSA.Obj.El q77.obj) => @ipair._proof_1 Throw (ProdObj Level Jog) (q57 (ieval q64 (ieval q78 q88))) (ipair (q65 (ieval q78 q88)) (q79 q88)) :);
        have q91 := (@legal_auto _ _ _ q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Throw)
        (ProdObj Level Jog)) q77 :); have q92 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q91 (Plot.app (Plot.asLegal q58 q77) q85) :); have q95 := (fun (q93 : NSA.Obj.El q77.obj) => @ipair._proof_1 Level Jog (q65 (ieval q78 q93))
        (q79 q93) :); have q96 := (@legal_auto _ _ _ q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Level) Jog) q77 :); have q97 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q96 (Plot.app (Plot.asLegal q66 q77) q84) :); have q98 := (Transfer.Prog.plot_push _ (fun ρ =>
        ρ.1.2) q97 q80 :); have q99 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q65 (ieval q78 i)) (q79 i)) q92 (@Transfer.Prog.plot_read _ _ _ _ _ _ q95 q98) :); have q100 := (@Transfer.Prog.plot_push _ _
        (fun ρ => ρ.1.2) _ _ (fun i => ipair (q57 (ieval q64 (ieval q78 i))) (ipair (q65 (ieval q78 i)) (q79 i))) q87 (@Transfer.Prog.plot_read _ _ _ _ _ _ q90 q99) :); (@Plot.app _ _ _ _ _ _ _ _ (l q77) (fun i => ipair (q43 (ieval q56
        (ieval q64 (ieval q78 i)))) (ipair (q57 (ieval q64 (ieval q78 i))) (ipair (q65 (ieval q78 i)) (q79 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q83 q100) :) :); have q103 := (@plot_fun q63 (fun i => NSA.Obj.El Jog) (fun i x =>
        Scale.R G) q4 q34 (fun i => instLawElInternalSpaceDyn Jog) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i k => f (ipair (q43 (ieval q56 (ieval q64 i))) (ipair (q57 (ieval q64 i)) (ipair (q65 i) k)))) q102 :);
        (Plot.app q76 q103 :) :); have q106 := (@plot_fun q55 (fun i => NSA.Obj.El Level) (fun i x => Scale.R G) q4 q34 (fun i => instLawElInternalSpaceDyn Level) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => ravg
        fun k => f (ipair (q43 (ieval q56 i)) (ipair (q57 i) (ipair j k)))) q104 :); (Plot.app q62 q106 :) :); have q109 := (@plot_fun q42 (fun i => NSA.Obj.El Throw) (fun i x => Scale.R G) q4 q34 (fun i => instLawElInternalSpaceDyn Throw)
        (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Scale.sum fun j => ravg fun k => f (ipair (q43 i) (ipair i_1 (ipair j k)))) q107 :); (Plot.app q54 q109 :)
      have q111 := instHFiniteHFin breadth
      have q112 := @legal_fun (NSA.Obj.El T) (fun x => Scale.R G) q4 q34 (instLawElInternalSpaceDyn T) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Scale.sum fun j => ravg fun k => f (ipair i (ipair i_1
        (ipair j k)))) q110
      have q113 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El T) ravg (instSummatorRElReval q38) (fun i => ravg fun i_1 => Scale.sum fun j => ravg fun k => f (ipair i (ipair i_1 (ipair j k)))) q112
      have q114 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q39 q40 _ (@instSupportSupp T q38)
      have q115 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.mul_left _ (countR G) q41) q113 True.intro q0)); intro t
  rw [ravg_prod (by exact fun I => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) T (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) Rain) t) J) ‹Plot x›)))]
  (suffices q0 : ∀ (i : NSA.Obj.El Throw), (countR G * ravg fun j => f (ipair t (ipair i j))) = Scale.sum fun j => ravg fun k => f (ipair t (ipair i (ipair j k))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _ _
      let q4 : (Space.{1}) := internalSpace Dyn
      let q5 := ProdObj Level Jog
      have q8 := @testable_prod _ _ instTestableLevel instTestableJog
      have q11 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
      have q15 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
      have q25 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
      let q26 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) T (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty T) Rain) t
      have q30 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q31 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Throw) q5
      let q38 := Space.witness q4
      have q40 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Throw) (q3 : Plot q2) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q5 q1 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q1) q6) (fun (q7 : NSA.Obj.El q1.obj) => q8) (plot_proof (fun (q7 : NSA.Obj.El q1.obj) => q8)) :); have q12 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => q11) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun
        (q10 : NSA.Obj.El q1.obj) => q11) q12 :); have q16 := (plot_proof (fun (q14 : NSA.Obj.El q1.obj) => q15) :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ q13 (fun (q14 : NSA.Obj.El q1.obj) => q15) q16 :); have q37 := (fun (q18 : Probe)
        (q19 : NSA.Obj.El (Arr q18.obj q1.obj)) (q20 : NSA.Obj.El q18.obj → NSA.Obj.El q5) (q21 : Plot q20) => have q24 := (fun (q22 : NSA.Obj.El q18.obj) => @ipair._proof_1 T Rain t (ipair (q2 (ieval q19 q22)) (q20 q22)) :);
        have q29 := (fun (q27 : NSA.Obj.El q18.obj) => @ipair._proof_1 Throw q5 (q2 (ieval q19 q27)) (q20 q27) :); have q32 := (Plot.app (@legal_ieval_const q18.obj q1.obj q19 q18) (plot_id q18) :); have q33 := (Transfer.Prog.plot_push _
        (fun ρ => ρ.1.2) (@legal_auto _ _ _ q30 q31 q18) (Plot.app (Plot.asLegal q3 q18) q32) :); have q34 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q33 q21 :); have q35 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i =>
        ipair (q2 (ieval q19 i)) (q20 i)) (@legal_auto _ _ _ q25 q26 q18) (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q34) :); (@Plot.app _ _ _ _ _ _ _ _ (l q18) (fun i => ipair t (ipair (q2 (ieval q19 i)) (q20 i)))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q35) :) :); have q39 := (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => Scale.R G) q4 q38 (fun i => instLawElInternalSpaceDyn q5) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
        (fun i j => f (ipair t (ipair (q2 i) j))) q37 :); (Plot.app q17 q39 :)
      have q41 := @legal_fun (NSA.Obj.El Throw) (fun x => Scale.R G) q4 q38 (instLawElInternalSpaceDyn Throw) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => f (ipair t (ipair i j))) q40
      have q42 := instHFiniteHFin breadth
      let q43 := HDist.measure (HDist.unif Throw)
      have q44 := @HMeasure.slim_of_testable _ q43 instTestableThrow
      have q45 := @instModMassMeasure Throw G (HDist.unif Throw)
      have q46 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Throw) ravg (instSummatorRElReval q43) (fun i => ravg fun j => f (ipair t (ipair i j))) q41
      have q93 := instHFiniteHFin skips
      have q95 := fun (q47 : Probe) (q48 : NSA.Obj.El q47.obj → NSA.Obj.El Throw) (q49 : Plot q48) => have q50 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Level q47 :); have q52 := (fun (q51 : NSA.Obj.El q47.obj) =>
        @instSmallLevel _ qi1 :); have q53 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G q47) q50) q52 (plot_proof q52) :); have q92 := (fun (q54 : Probe) (q55 : NSA.Obj.El (Arr q54.obj q47.obj))
        (q56 : NSA.Obj.El q54.obj → NSA.Obj.El Level) (q57 : Plot q56) => have q58 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Jog q54 :); have q60 := (fun (q59 : NSA.Obj.El q54.obj) => instTestableJog :);
        have q61 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q54) q58) q60 (plot_proof q60) :); have q63 := (fun (q62 : NSA.Obj.El q54.obj) => instHFiniteHFin skips :); have q64 := (@Plot.app _ _ _ _ _ _ _ _ q61 q63
        (plot_proof q63) :); have q66 := (fun (q65 : NSA.Obj.El q54.obj) => instNonemptyElJog :); have q67 := (@Plot.app _ _ _ _ _ _ _ _ q64 q66 (plot_proof q66) :); have q90 := (fun (q68 : Probe) (q69 : NSA.Obj.El (Arr q68.obj q54.obj))
        (q70 : NSA.Obj.El q68.obj → NSA.Obj.El Jog) (q71 : Plot q70) => have q74 := (fun (q72 : NSA.Obj.El q68.obj) => @ipair._proof_1 T Rain t (ipair (q48 (ieval q55 (ieval q69 q72))) (ipair (q56 (ieval q69 q72)) (q70 q72))) :);
        have q77 := (fun (q75 : NSA.Obj.El q68.obj) => @ipair._proof_1 Throw q5 (q48 (ieval q55 (ieval q69 q75))) (ipair (q56 (ieval q69 q75)) (q70 q75)) :); have q78 := (Plot.app (@legal_ieval_const q68.obj q54.obj q69 q68)
        (plot_id q68) :); have q79 := (Plot.app (@legal_ieval_const q54.obj q47.obj q55 q68) q78 :); have q80 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q30 q31 q68) (Plot.app (Plot.asLegal q49 q68) q79) :);
        have q83 := (fun (q81 : NSA.Obj.El q68.obj) => @ipair._proof_1 Level Jog (q56 (ieval q69 q81)) (q70 q81) :); have q84 := (@legal_auto _ _ _ q30 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Level) Jog) q68 :); have q85 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q84 (Plot.app (Plot.asLegal q57 q68) q78) :);
        have q86 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q85 q71 :); have q87 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q56 (ieval q69 i)) (q70 i)) q80 (@Transfer.Prog.plot_read _ _ _ _ _ _ q83 q86) :);
        have q88 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q48 (ieval q55 (ieval q69 i))) (ipair (q56 (ieval q69 i)) (q70 i))) (@legal_auto _ _ _ q25 q26 q68) (@Transfer.Prog.plot_read _ _ _ _ _ _ q77 q87) :);
        (@Plot.app _ _ _ _ _ _ _ _ (l q68) (fun i => ipair t (ipair (q48 (ieval q55 (ieval q69 i))) (ipair (q56 (ieval q69 i)) (q70 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q74 q88) :) :); have q91 := (@plot_fun q54 (fun i =>
        NSA.Obj.El Jog) (fun i x => Scale.R G) q4 q38 (fun i => instLawElInternalSpaceDyn Jog) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i k => f (ipair t (ipair (q48 (ieval q55 i)) (ipair (q56 i) k)))) q90 :);
        (Plot.app q67 q91 :) :); have q94 := (@plot_fun q47 (fun i => NSA.Obj.El Level) (fun i x => Scale.R G) q4 q38 (fun i => instLawElInternalSpaceDyn Level) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => ravg fun k =>
        f (ipair t (ipair (q48 i) (ipair j k)))) q92 :); (Plot.app q53 q94 :)
      have q96 := @instSmallLevel _ qi1
      have q97 := @legal_fun (NSA.Obj.El Throw) (fun x => Scale.R G) q4 q38 (instLawElInternalSpaceDyn Throw) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun j => ravg fun k => f (ipair t (ipair i
        (ipair j k)))) q95
      have q98 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Throw) ravg (instSummatorRElReval q43) (fun i => Scale.sum fun j => ravg fun k => f (ipair t (ipair i (ipair j k)))) q97
      have q99 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q44 q45 _ (@instSupportSupp Throw q43)
      have q100 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.mul_left _ (countR G) q46) q98 True.intro q0)); intro i
  rw [ravg_prod (by exact fun I => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) T (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) Rain) t) J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Throw (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Throw) (Level ×ᵢ Jog)) i) J) ‹Plot x›))))),ravg,rexpect_unif
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto Jog J)) (plot_proof fun i => instTestableJog)) (plot_proof fun i => instHFiniteHFin skips)) (plot_proof fun i =>
          instNonemptyElJog)) (plot_fun fun J_1 r x_1 a => Plot.app (l J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) T (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) Rain) t) J_1) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Throw (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Throw) (Level ×ᵢ Jog)) i) J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Level) Jog) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))))))))]
  rw [hcard_hFin,count]
  exact mul_div_cancel₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 _ _ _
                               let q2 : (Hy ℝ) := hnatCast height
                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                               let q6 := Tropic.Step.one q5
                               have q7 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 510000000 rfl
                               let q8 := Q 509400000
                               have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 510000000) q6) (@Iff.refl _) (Q_gap q7)
                               have q10 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q6 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                               let q11 := Scale.R.val (Scale.res G q2)
                               let q12 := q2 - q11
                               let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q6) (Tropic.fork q5 2 (fun h => q8) fun h => Tropic.Op.sub q5 q2 q8))
                                                                  (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q2) fun h => Tropic.Step.cost q5 q8) (Tropic.fork q5 6 (fun h => Q 510000000) fun h => q11)) }
                               have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl)
                               have q15 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v G) q8) _ q14
                               have q16 := Tropic.spot_intro q5 q13 5 (Tropic.Step.cost q5 q8) 11 rfl rfl
                               have q17 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) q8)
                               have q18 := Tropic.Mag.marked _ _ _ _ _ q16 (Tropic.Mag.rightMark _ _ _ _ q17)
                               have q21 := fun (q19 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                                 (Tropic.Step.of_zero q5 q8 true q19)
                               let q22 := Tropic.Step.two q5
                               have q23 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v G) q8)
                               have q24 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q5 q8) q21 q23
                               have q27 := Tropic.spot_intro q5 q13 3 (Tropic.Op.sub q5 q2 q8) 11 rfl rfl
                               have q28 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q8) (@QN_cast _))
                               have q33 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ q27 q8 _ (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl)
                                 (@Tropic.Op.subRow q5 q2 q8)))
                               have q35 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q8) (@QN_cast _))
                               have q38 := fun (q32 : ¬Tropic.Cmp q5 q22 q8 q2) => have q34 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl) q32 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 11 4))) q34 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q27 q35) :);
                                 (Tropic.Lin.finish q5 q13 true q8 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot
                                    (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))) :)
                               have q41 := fun (q31 : Tropic.Good q5 true true q2) => have q39 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (QN 509400000)) q31 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q21 q39 :)
                               have q43 := fun (q25 : ¬Tropic.Cmp q5 q22 q2 q8) => have q26 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) q25 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 11 2))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q27 q28) :); have q30 := (Tropic.Lin.plus _ _ _ _ _
                                 (@Tropic.Lin.ofZero q5 q13 _ q2 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 3 _ 11 rfl rfl) q8 _ (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl)
                                 (@Tropic.Op.subRow q5 q2 q8))) _ q29 :); (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q30 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) q41 :)
                               have q44 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q21
                               have q45 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) (Classical.byContradiction q43) q44 q23
                               have q46 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q15 _ q18) _ (Tropic.Mag.plus _ _ _ _ q24 _ q45)
                               have q49 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 q2 11 rfl rfl) q3 q10 _ q46
                                 (@Tropic.checked q5 q13 _ 11 rfl rfl) :); have q48 := (Tropic.Mag.joinOut _ _ _ _ q47 (@Tropic.Mag.forceOut q5 q13 _ q8 q6 _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) _ _
                                 (@Tropic.spot_intro q5 q13 6 _ 11 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q5 q13 _ _ _ _ (@Tropic.spot_intro q5 q13 6 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) (@tall _ qi1)
                                 (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.leftMark q5 _ _ q8 q17)) (@Tropic.checked q5 q13 _ 11 rfl rfl)) :); (Tropic.Mag.finish _ _ q48 :)
                               have q50 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q49)
                               have q51 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q12) (@Iff.refl _) q50
                               have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 0 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 7 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 q11)
                               have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ q27 q8 _ (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl)
                                 (@Tropic.Op.subRow q5 q2 q8)))
                               have q65 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
                               have q67 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                               have q69 := fun (q1 : ¬countR G ≠ 0) => have q56 := (fun (q55 : ¬countR G = 0) => q1 (Iff.mpr (Iff.refl (¬countR G = 0)) q55) :); have q57 := (@Iff.mp _ (Tropic.Good q5 false false q11) (@RTrop.eq G
                                 (countR G) 0) (Classical.byContradiction q56) :); have q58 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q13 7 q11 11 rfl rfl) (Tropic.Step.of_zero q5 q11 true q57) :);
                                 have q59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q54) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q58 :); have q63 := (fun (q52 : ¬Tropic.Promo q5 true q8 q12) =>
                                 have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q12 11 rfl rfl) q52 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q60
                                 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q27 q35) :); (Tropic.Lin.finish q5 q13 true q8 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl)
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 11 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q61) 0
                                 (@Tropic.checked q5 q13 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))) :) :); have q64 := (Tropic.Step.promo_cmp _ _ _ _
                                 (Classical.byContradiction q63) :); have q66 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q12 11 rfl rfl) q64 q21 (Tropic.Mag.twoMark q5
                                 (Scale.v G)) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) q51 (Tropic.Step.cmp_link _ q22 _ _ q64 q21) _
                                 (Tropic.Mag.plus _ _ _ _ q65 _ q66) q67 :); (Tropic.Mag.finish _ _ q68 :)
                               exact Classical.byContradiction q69))

abbrev At (f : T → Throw → Level → Jog → G.R) (w : Samples T) :=
  f (ifst w) (ifst (isnd w)) (ifst (isnd (isnd w))) (isnd (isnd (isnd w)))

theorem pay_at (f : T → Throw → Level → Jog → G.R) (l : Legal f) :
    countR G * ravg (At f) =
      ravg (fun t => ravg (fun i => Scale.sum (fun j => ravg (f t i j)))) := by
  rw [pay_layers (At f) (by unfold At; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ =>
                              ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) Rain) J) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ =>
                              ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Throw) (Level ×ᵢ Jog)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ =>
                              ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (Throw ×ᵢ Level ×ᵢ Jog)) J) ‹Plot x›))))) (Transfer.Prog.plot_read
                              ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
                              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Level) Jog) J)
                              (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                              (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Throw)
                              (Level ×ᵢ Jog)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                              ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T)
                              (Throw ×ᵢ Level ×ᵢ Jog)) J) ‹Plot x›))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
       (GermKit.U.standard Type) Transfer.Prog.empty Level) Jog) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Throw) (Level ×ᵢ Jog)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (Throw ×ᵢ Level ×ᵢ Jog)) J) ‹Plot x›)))))))]
  simp only [At,ifst_ipair,isnd_ipair]

namespace Stock

variable {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
    {pos : 0 < V.dim} (z : Stock T pos)

/-- Sector: layer j at shift i. -/
abbrev part (t : T) (i : Throw) (j : Level) : V.Sector :=
  (bins G).part i (z.X full t) j
theorem legal_part : Legal z.part := by unfold part; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part (bins G) J_2) (legal_auto V J_2))
                                          (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.app (Ray.legal_val J_2) (legal_auto (X z full) J_2)) (Plot.app
                                          (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) ‹Plot x_2›

abbrev piece (w : Samples T) :=
  z.part (ifst w) (ifst (isnd w)) (ifst (isnd (isnd w)))

theorem legal_piece : Legal z.piece := by unfold piece; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_part z J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ =>
                                            ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                            (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) Rain) J) ‹Plot x›))) (Transfer.Prog.plot_read
                                            ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
                                            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Throw)
                                            (Level ×ᵢ Jog)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
                                            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (Throw ×ᵢ Level ×ᵢ Jog)) J) ‹Plot x›))))) (Transfer.Prog.plot_read
  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
  (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Level) Jog) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
  (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Throw) (Level ×ᵢ Jog)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty T) (Throw ×ᵢ Level ×ᵢ Jog)) J) ‹Plot x›))))))

theorem capacity : countR G * ravg (fun w => (z.piece w).obj.dim) = V.dim := by
  refine (pay_at (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (legal_dim J_3) (Plot.app (Plot.app (Sector.legal_obj J_3) (legal_auto V J_3))
    (Plot.app (Plot.app (Plot.app (legal_part z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
    (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (fun t i j _ =>
    (z.part t i j).obj.dim)).trans ?_
  (suffices q0 : ∀ (i : NSA.Obj.El T), (ravg fun (i_1 : NSA.Obj.El Throw) => Scale.sum fun (j : NSA.Obj.El Level) => ravg fun (x : NSA.Obj.El Jog) => dim (Sector.obj (part z i i_1 j))) = dim V from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q4 : (Space.{1}) := internalSpace Dyn
      let q50 := Space.witness q4
      have q53 := instHFiniteHFin skips
      have q56 := @instSmallLevel _ qi1
      have q58 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El T) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Throw q1 :); have q7 := (fun (q6 : NSA.Obj.El q1.obj) =>
        instTestableThrow :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q1) q5) q7 (plot_proof q7) :); have q10 := (fun (q9 : NSA.Obj.El q1.obj) => instHFiniteHFin breadth :);
        have q11 := (@Plot.app _ _ _ _ _ _ _ _ q8 q10 (plot_proof q10) :); have q13 := (fun (q12 : NSA.Obj.El q1.obj) => instNonemptyElThrow :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q11 q13 (plot_proof q13) :); have q55 := (fun
        (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q1.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El Throw) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Level q15 :); have q21 := (fun
        (q20 : NSA.Obj.El q15.obj) => @instSmallLevel _ qi1 :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G q15) q19) q21 (plot_proof q21) :); have q52 := (fun (q23 : Probe) (q24 : NSA.Obj.El
        (Arr q23.obj q15.obj)) (q25 : NSA.Obj.El q23.obj → NSA.Obj.El Level) (q26 : Plot q25) => have q27 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Jog q23 :); have q29 := (fun (q28 : NSA.Obj.El q23.obj) =>
        instTestableJog :); have q30 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q23) q27) q29 (plot_proof q29) :); have q32 := (fun (q31 : NSA.Obj.El q23.obj) => instHFiniteHFin skips :);
        have q33 := (@Plot.app _ _ _ _ _ _ _ _ q30 q32 (plot_proof q32) :); have q35 := (fun (q34 : NSA.Obj.El q23.obj) => instNonemptyElJog :); have q36 := (@Plot.app _ _ _ _ _ _ _ _ q33 q35 (plot_proof q35) :); have q49 := (fun
        (q37 : Probe) (q38 : NSA.Obj.El (Arr q37.obj q23.obj)) (q39 : NSA.Obj.El q37.obj → NSA.Obj.El Jog) (q40 : Plot q39) => have q41 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q37 :); have q42 := (Plot.app
        (@legal_ieval_const q37.obj q23.obj q38 q37) (plot_id q37) :); have q43 := (Plot.app (@legal_ieval_const q23.obj q15.obj q24 q37) q42 :); have q44 := (Plot.app (@legal_ieval_const q15.obj q1.obj q16 q37) q43 :);
        have q45 := (Plot.app (@legal_part _ qi1 _ qi2 qi3 qi4 _ _ _ pos z q37) (Plot.app (Plot.asLegal q3 q37) q44) :); have q46 := (Plot.app q45 (Plot.app (Plot.asLegal q18 q37) q43) :); have q47 := (Plot.app q46 (Plot.app
        (Plot.asLegal q26 q37) q42) :); have q48 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q37) q41) q47 :); (Plot.app (@legal_dim G κ C q37) q48 :) :); have q51 := (@plot_fun q23 (fun i => NSA.Obj.El Jog) (fun i x =>
        Scale.R G) q4 q50 (fun i => instLawElInternalSpaceDyn Jog) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => dim (Sector.obj (part z (q2 (ieval q16 (ieval q24 i))) (q17 (ieval q24 i)) (q25 i)))) q49 :);
        (Plot.app q36 q51 :) :); have q54 := (@plot_fun q15 (fun i => NSA.Obj.El Level) (fun i x => Scale.R G) q4 q50 (fun i => instLawElInternalSpaceDyn Level) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun
        (i : NSA.Obj.El q15.obj) (j : NSA.Obj.El Level) => ravg fun (x : NSA.Obj.El Jog) => dim (Sector.obj (part z (q2 (ieval q16 i)) (q17 i) j))) q52 :); (Plot.app q22 q54 :) :); have q57 := (@plot_fun q1 (fun i => NSA.Obj.El Throw)
        (fun i x => Scale.R G) q4 q50 (fun i => instLawElInternalSpaceDyn Throw) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i : NSA.Obj.El q1.obj) (i_1 : NSA.Obj.El Throw) => Scale.sum fun (j : NSA.Obj.El Level) => ravg fun
        (x : NSA.Obj.El Jog) => dim (Sector.obj (part z (q2 i) i_1 j))) q55 :); (Plot.app q14 q57 :)
      have q59 := instHFiniteHFin breadth
      have q60 := @legal_fun (NSA.Obj.El T) (fun x => Scale.R G) q4 q50 (instLawElInternalSpaceDyn T) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i : NSA.Obj.El T) => ravg fun (i_1 : NSA.Obj.El Throw) => Scale.sum fun
        (j : NSA.Obj.El Level) => ravg fun (x : NSA.Obj.El Jog) => dim (Sector.obj (part z i i_1 j))) q58
      have q61 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif T)) qi3
      have q62 := @instModMassMeasure T G (HDist.unif T)
      have q63 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El T) ravg (instSummatorRElReval (HDist.measure (HDist.unif T))) (fun (i : NSA.Obj.El T) => ravg fun (i_1 : NSA.Obj.El Throw) => Scale.sum fun (j : NSA.Obj.El Level) => ravg
        fun (x : NSA.Obj.El Jog) => dim (Sector.obj (part z i i_1 j))) q60
      have q64 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q61) (dim V) rfl
      have q65 := @instSupportSupp T (HDist.measure (HDist.unif T))
      have q66 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q61 q62 _ q65
      have q67 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q63 q64 True.intro q0)); intro t; 
                      (suffices q0 : ∀ (i : NSA.Obj.El Throw), (Scale.sum fun (j : NSA.Obj.El Level) => ravg fun (x : NSA.Obj.El Jog) => dim (Sector.obj (part z t i j))) = dim V from (by
                          set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1 qi2 qi3 qi4
                          let q34 : (Space.{1}) := Space.witness (internalSpace Dyn)
                          have q37 := instHFiniteHFin skips
                          have q39 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Throw) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Level q1 :); have q6 := (fun
                            (q5 : NSA.Obj.El q1.obj) => @instSmallLevel _ qi1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G q1) q4) q6 (plot_proof q6) :); have q36 := (fun (q8 : Probe) (q9 : NSA.Obj.El
                            (Arr q8.obj q1.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El Level) (q11 : Plot q10) => have q12 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) Jog q8 :); have q14 := (plot_proof (fun
                            (q13 : NSA.Obj.El q8.obj) => instTestableJog) :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q8) q12) (fun (q13 : NSA.Obj.El q8.obj) => instTestableJog) q14 :); have q17 := (fun
                            (q16 : NSA.Obj.El q8.obj) => instHFiniteHFin skips :); have q18 := (@Plot.app _ _ _ _ _ _ _ _ q15 q17 (plot_proof q17) :); have q20 := (fun (q19 : NSA.Obj.El q8.obj) => instNonemptyElJog :);
                            have q21 := (@Plot.app _ _ _ _ _ _ _ _ q18 q20 (plot_proof q20) :); have q33 := (fun (q22 : Probe) (q23 : NSA.Obj.El (Arr q22.obj q8.obj)) (q24 : NSA.Obj.El q22.obj → NSA.Obj.El Jog) (q25 : Plot q24) =>
                            have q26 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q22 :); have q27 := (Plot.app (@legal_part _ qi1 _ qi2 qi3 qi4 _ _ _ pos z q22) (@legal_auto _ _ _ (NSA.instAllLegalEl T) t q22) :);
                            have q28 := (Plot.app (@legal_ieval_const q22.obj q8.obj q23 q22) (plot_id q22) :); have q29 := (Plot.app (@legal_ieval_const q8.obj q1.obj q9 q22) q28 :); have q30 := (Plot.app q27 (Plot.app
                            (Plot.asLegal q3 q22) q29) :); have q31 := (Plot.app q30 (Plot.app (Plot.asLegal q11 q22) q28) :); have q32 := (Plot.app (Plot.app (@Sector.legal_obj G κ C q22) q26) q31 :); (Plot.app
                            (@legal_dim G κ C q22) q32 :) :); have q35 := (@plot_fun q8 (fun i => NSA.Obj.El Jog) (fun i x => Scale.R G) (internalSpace Dyn) q34 (fun i => instLawElInternalSpaceDyn Jog) (fun i x =>
                            Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => dim (Sector.obj (part z t (q2 (ieval q9 i)) (q10 i)))) q33 :); (Plot.app q21 q35 :) :); have q38 := (@plot_fun q1 (fun i => NSA.Obj.El Level) (fun i x =>
                            Scale.R G) (internalSpace Dyn) q34 (fun i => instLawElInternalSpaceDyn Level) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i : NSA.Obj.El q1.obj) (j : NSA.Obj.El Level) => ravg fun
                            (x : NSA.Obj.El Jog) => dim (Sector.obj (part z t (q2 i) j))) q36 :); (Plot.app q7 q38 :)
                          have q40 := @instSmallLevel _ qi1
                          have q41 := @legal_fun (NSA.Obj.El Throw) (fun x => Scale.R G) (internalSpace Dyn) q34 (instLawElInternalSpaceDyn Throw) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun (i : NSA.Obj.El Throw) => Scale.sum
                            fun (j : NSA.Obj.El Level) => ravg fun (x : NSA.Obj.El Jog) => dim (Sector.obj (part z t i j))) q39
                          have q42 := instHFiniteHFin breadth
                          have q43 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif Throw)) instTestableThrow
                          have q44 := @instModMassMeasure Throw G (HDist.unif Throw)
                          have q45 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Throw) ravg (instSummatorRElReval (HDist.measure (HDist.unif Throw))) (fun (i : NSA.Obj.El Throw) => Scale.sum fun (j : NSA.Obj.El Level) => ravg fun
                            (x : NSA.Obj.El Jog) => dim (Sector.obj (part z t i j))) q41
                          have q46 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q43) (dim V) rfl
                          have q47 := @instSupportSupp Throw (HDist.measure (HDist.unif Throw))
                          have q48 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q43 q44 _ q47
                          have q49 := @Scale.instIsStrictOrderedRingR G
                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q45 q46 True.intro q0)); intro i
  simp only [ravg_const]
  exact Slices.dim ((bins G).slices i (z.X full t))

set_option maxHeartbeats 4000000 in
abbrev tray : Tray (room (Samples T) pos) where
  box := z.piece
  legal := by exact fun I => legal_piece z I
  pos := by
    change 0 < ravg (fun w => (z.piece w).obj.dim)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
     have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
     have q4 := @instHFiniteProdObj _ _ qi2 q3
     have q5 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
     have q6 := @instNonemptyElProdObj _ _ instNonemptyElThrow q5
     have q7 := @instNonemptyElProdObj _ _ qi4 q6
     let q8 := ravg fun w => dim (Sector.obj (piece z w))
     let q9 : (Hy ℝ) := hnatCast height
     have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
     let q13 := Tropic.Step.one q12
     have q14 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 510000000 rfl
     let q15 := Q 509400000
     have q16 := @Iff.mp _ (¬Tropic.Cmp q12 q15 (Q 510000000) q13) (@Iff.refl _) (Q_gap q14)
     have q17 := Tropic.Step.cmp_link q12 (Scale.v G) (Q 510000000) q13 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q16)
     let q18 := Scale.R.val (Scale.res G q9)
     let q19 := q9 - q18
     let q20 := Scale.R.val q8
     let q21 := Scale.R.val (countR G) * q20
     let q22 := Scale.R.val (dim V)
     let q23 : (Tropic.Basis q12) := { base := 11, env := Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q19) fun h => q13) (Tropic.fork q12 2 (fun h => q15) (Tropic.fork q12 3 (fun h => Tropic.Op.sub q12 q9 q15) fun h =>
                                         q9))) (Tropic.fork q12 7 (Tropic.fork q12 5 (fun h => Tropic.Step.cost q12 q15) (Tropic.fork q12 6 (fun h => Q 510000000) fun h => q18)) (Tropic.fork q12 8 (fun h => Tropic.Op.sub q12 q21 q22)
       (Tropic.fork q12 9 (fun h => q22) fun h => q21))) }
     have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q23 1 q13 11 rfl rfl)
     let q25 := Tropic.Mag.join q12 (Scale.v G) q15
     have q26 := Tropic.Mag.rightMark q12 q25 (Scale.v G) q15 (Tropic.Mag.rootMark q12 q25)
     have q27 := Tropic.spot_intro q12 q23 5 (Tropic.Step.cost q12 q15) 11 rfl rfl
     have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q24) _ (Tropic.Mag.marked _ _ _ _ _ q27 q26)
     have q31 := fun (q29 : Tropic.Good q12 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q12 true true q15) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q12 q15 true q29)
     let q32 := Tropic.Step.two q12
     have q33 := Tropic.Mag.weak q12 q23 q25 q32 q15 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q12 q23 2 q15 11 rfl rfl) (Tropic.Step.cost q12 q15) (Tropic.Pack.spot (Nat.pow 11 5)) q27 (Tropic.Step.cost_lb q12 q15) q31
       (Tropic.Mag.twoMark q12 q25)
     have q36 := Tropic.spot_intro q12 q23 3 (Tropic.Op.sub q12 q9 q15) 11 rfl rfl
     have q37 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q9 q15) (@QN_cast _))
     have q42 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q12 q23 _ (@Tropic.Lin.radd q12 q23 _ _ q36 q15 _ (Tropic.spot_intro q12 q23 2 q15 11 rfl rfl) q9 _ (Tropic.spot_intro q12 q23 4 q9 11 rfl rfl)
       (@Tropic.Op.subRow q12 q9 q15)))
     have q44 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q12 q9 q15) (@QN_cast _))
     have q47 := fun (q41 : ¬Tropic.Cmp q12 q32 q15 q9) => have q43 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q23 4 q9 11 rfl rfl) q41 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 4))) q43 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q36 q44) :);
       (Tropic.Lin.finish q12 q23 true q15 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q12 q23 2 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
          (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 3))))
          (Tropic.Lin.plus _ _ _ _ _ q42 _ q45) 0 (@Tropic.checked q12 q23 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q15) (@And.left _ _ (@Q_large _))) :)
     have q50 := fun (q40 : Tropic.Good q12 true true q9) => have q48 := (Tropic.Step.sign_zero q12 q9 (trop_hnatCast (QN 509400000)) q40 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q31 q48 :)
     have q52 := fun (q34 : ¬Tropic.Cmp q12 q32 q9 q15) => have q35 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q23 2 q15 11 rfl rfl) q34 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 2))) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q36 q37) :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q23 _ q9 _ (@Tropic.Lin.radd q12 q23 _ _
       (@Tropic.spot_intro q12 q23 3 _ 11 rfl rfl) q15 _ (Tropic.spot_intro q12 q23 2 q15 11 rfl rfl) q9 _ (Tropic.spot_intro q12 q23 4 q9 11 rfl rfl) (@Tropic.Op.subRow q12 q9 q15))) _ q38 :);
       (Tropic.Lin.finish q12 q23 true q9 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q12 q23 4 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
          (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q39 0
          (@Tropic.checked q12 q23 _ 11 rfl rfl) q50 :)
     have q53 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q31
     have q54 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q23 4 q9 11 rfl rfl) _ _ (Tropic.spot_intro q12 q23 2 q15 11 rfl rfl) (Classical.byContradiction q52) q53 (Tropic.Mag.twoMark q12 q25)
     have q55 := Tropic.Mag.plus _ _ _ _ q28 _ (Tropic.Mag.plus _ _ _ _ q33 _ q54)
     have q58 := fun (q10 : ¬Tropic.Cmp q12 (Scale.v G) q9 q13) => have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 1 q13 11 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 4 q9 11 rfl rfl) q10 q17 _ q55
       (@Tropic.checked q12 q23 _ 11 rfl rfl) :); have q57 := (Tropic.Mag.joinOut _ _ _ _ q56 (@Tropic.Mag.forceOut q12 q23 q25 q15 q13 _ (Tropic.spot_intro q12 q23 1 q13 11 rfl rfl) _ _ (@Tropic.spot_intro q12 q23 6 _ 11 rfl rfl) q16 q17 _
       (@Tropic.Mag.weak q12 q23 q25 _ _ _ (@Tropic.spot_intro q12 q23 6 _ 11 rfl rfl) q13 _ (Tropic.spot_intro q12 q23 1 q13 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q16) (@Tropic.Mag.leftMark q12 q25 _ q15
       (Tropic.Mag.rootMark q12 q25))) (@Tropic.checked q12 q23 _ 11 rfl rfl)) :); (Tropic.Mag.finish _ _ q57 :)
     have q59 := Tropic.Op.impApp _ _ (@Scale.res_approx G q9) (Classical.byContradiction q58)
     have q60 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q13 q19) (@Iff.refl _) q59
     have q62 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q23 0 q19 11 rfl rfl) _ _ (Tropic.spot_intro q12 q23 7 q18 11 rfl rfl) _ _ (Tropic.spot_intro q12 q23 4 q9 11 rfl rfl) (Tropic.Op.subRow q12 q9 q18)
     have q63 := Tropic.Lin.rzPlus _ _ _ q62 _ (@Tropic.Lin.rzNeg q12 q23 _ (@Tropic.Lin.radd q12 q23 _ _ q36 q15 _ (Tropic.spot_intro q12 q23 2 q15 11 rfl rfl) q9 _ (Tropic.spot_intro q12 q23 4 q9 11 rfl rfl)
       (@Tropic.Op.subRow q12 q9 q15)))
     have q66 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzNeg q12 q23 _ (@Tropic.Lin.radd q12 q23 _ _ (@Tropic.spot_intro q12 q23 8 _ 11 rfl rfl) q22 _ (Tropic.spot_intro q12 q23 9 q22 11 rfl rfl) q21 _
       (@Tropic.spot_intro q12 q23 10 q21 11 rfl rfl) (@Tropic.Op.subRow q12 q21 q22)))
     have q72 := @Iff.mp (Scale.R.val (countR G * q8) = q22) (Tropic.Good q12 false false (Tropic.Op.sub q12 q21 q22)) (Tropic.Op.eqSub q12 q21 q22) (@Iff.mp _ _ (@RTrop.eq G _ _) (@capacity G qi1 T qi2 qi3 qi4 κ C V pos z))
     have q73 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q12 q23 8 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ false q72)
     have q86 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q12 q23 1 q13 11 rfl rfl) _ _ (Tropic.spot_intro q12 q23 2 q15 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q17
     have q88 := Tropic.checked q12 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
     have q90 := fun (q1 : ¬0 < q8) => have q69 := (fun (q67 : ¬Tropic.Good q12 true true q20) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ q8) (@Iff.mpr _ _ (@Tropic.Op.ltNot q12 _ q20) q67)) :); have q76 := (fun
       (q65 : Tropic.Good q12 true false q18) => have q70 := (Tropic.Step.prod_sign q12 q18 q20 q21 rfl false true q65 (Classical.byContradiction q69) :); have q71 := (Tropic.Lin.ofGood _ _ _ q22 true _ _
       (Tropic.spot_intro q12 q23 10 q21 11 rfl rfl) q70 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) q71 (Tropic.Pack.spot (Nat.pow 11 8)) q73 :); (Tropic.Lin.finish q12 q23 true q22 true
       (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.spot_intro q12 q23 9 q22 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 9)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.spot (Nat.pow 11 8)))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q74) 0
       (@Tropic.checked q12 q23 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q12 _ q22) (@Iff.mp _ _ (@RTrop.lt G _ _) pos)) :) :); have q78 := (fun (q64 : Tropic.Promo q12 true q15 q18) => Tropic.Step.promo_sign _ _ _ _ q64
       (Tropic.Step.sign_cover _ _ q76) :); have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q23 7 q18 11 rfl rfl) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q63) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 7))) q79 :); have q84 := (fun (q61 : ¬Tropic.Promo q12 true q15 q19) => have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q23 0 q19 11 rfl rfl) q61 :);
       have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q81 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q36 q44) :); (Tropic.Lin.finish q12 q23 true q15 true
       (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q12 q23 2 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
       (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q82) 0
       (@Tropic.checked q12 q23 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q15) (@And.left _ _ (@Q_large _))) :) :); have q85 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84) :);
       have q87 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q12 q23 2 q15 11 rfl rfl) _ _ (Tropic.spot_intro q12 q23 0 q19 11 rfl rfl) q85 q31 (Tropic.Mag.twoMark q12 (Scale.v G)) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q12 q23 0 q19 11 rfl rfl) _ _ (Tropic.spot_intro q12 q23 1 q13 11 rfl rfl) q60 (Tropic.Step.cmp_link _ q32 _ _ q85 q31) _ (Tropic.Mag.plus _ _ _ _ q86 _ q87) q88 :); (Tropic.Mag.finish _ _ q89 :)
     exact Classical.byContradiction q90)

set_option maxHeartbeats 4000000 in
/-- Average sector length fraction is inverse layer count. -/
theorem share :
    z.tray.share = (countR G)⁻¹ := by
  unfold Tray.share; rw [room_mass]
  change ravg (fun w => (z.piece w).obj.dim) / _ = _
  rw [div_eq_iff pos.ne',← z.capacity, inv_mul_cancel_left₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qi1 _ _ _
                                                                 let q2 : (Hy ℝ) := hnatCast height
                                                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                 let q6 := Tropic.Step.one q5
                                                                 have q7 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 510000000 rfl
                                                                 let q8 := Q 509400000
                                                                 have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 510000000) q6) (@Iff.refl _) (Q_gap q7)
                                                                 have q10 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q6 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                 let q11 := Scale.R.val (Scale.res G q2)
                                                                 let q12 := q2 - q11
                                                                 let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q6) (Tropic.fork q5 2 (fun h => q8) fun h =>
                                                                                                    Tropic.Op.sub q5 q2 q8)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q2) fun h => Tropic.Step.cost q5 q8) (Tropic.fork q5 6 (fun h =>
                                                                   Q 510000000) fun h => q11)) }
                                                                 have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl)
                                                                 have q15 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v G) q8) _ q14
                                                                 have q16 := Tropic.spot_intro q5 q13 5 (Tropic.Step.cost q5 q8) 11 rfl rfl
                                                                 have q17 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) q8)
                                                                 have q18 := Tropic.Mag.marked _ _ _ _ _ q16 (Tropic.Mag.rightMark _ _ _ _ q17)
                                                                 have q21 := fun (q19 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _
                                                                   (@Q_large _)) (Tropic.Step.of_zero q5 q8 true q19)
                                                                 let q22 := Tropic.Step.two q5
                                                                 have q23 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v G) q8)
                                                                 have q24 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q5 q8) q21 q23
                                                                 have q27 := Tropic.spot_intro q5 q13 3 (Tropic.Op.sub q5 q2 q8) 11 rfl rfl
                                                                 have q28 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q8) (@QN_cast _))
                                                                 have q33 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ q27 q8 _ (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) q2 _
                                                                   (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q8)))
                                                                 have q35 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q8) (@QN_cast _))
                                                                 have q38 := fun (q32 : ¬Tropic.Cmp q5 q22 q8 q2) => have q34 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl) q32 :);
                                                                   have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q34 (Tropic.Pack.spot (Nat.pow 11 3))
                                                                   (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q27 q35) :); (Tropic.Lin.finish q5 q13 true q8 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl)
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                                                                     (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                     (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 0
                                                                                                                     (@Tropic.checked q5 q13 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _
                                                                   (@Q_large _))) :)
                                                                 have q41 := fun (q31 : Tropic.Good q5 true true q2) => have q39 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (QN 509400000)) q31 :);
                                                                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q21 q39 :)
                                                                 have q43 := fun (q25 : ¬Tropic.Cmp q5 q22 q2 q8) => have q26 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) q25 :);
                                                                   have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                   (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q27 q28) :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q2 _ (@Tropic.Lin.radd q5 q13 _ _
                                                                   (@Tropic.spot_intro q5 q13 3 _ 11 rfl rfl) q8 _ (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl)
                                                                   (@Tropic.Op.subRow q5 q2 q8))) _ q29 :); (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl)
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q30 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) q41 :)
                                                                 have q44 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q21
                                                                 have q45 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) (Classical.byContradiction q43) q44 q23
                                                                 have q46 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q15 _ q18) _ (Tropic.Mag.plus _ _ _ _ q24 _ q45)
                                                                 have q49 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _
                                                                   (@Tropic.spot_intro q5 _ 4 q2 11 rfl rfl) q3 q10 _ q46 (@Tropic.checked q5 q13 _ 11 rfl rfl) :); have q48 := (Tropic.Mag.joinOut _ _ _ _ q47
                                                                   (@Tropic.Mag.forceOut q5 q13 _ q8 q6 _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 6 _ 11 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q5 q13 _ _ _ _
                                                                   (@Tropic.spot_intro q5 q13 6 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.leftMark q5 _ _ q8 q17))
                                                                   (@Tropic.checked q5 q13 _ 11 rfl rfl)) :); (Tropic.Mag.finish _ _ q48 :)
                                                                 have q50 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q49)
                                                                 have q51 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q12) (@Iff.refl _) q50
                                                                 have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 0 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 7 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl)
                                                                   (Tropic.Op.subRow q5 q2 q11)
                                                                 have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ q27 q8 _ (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) q2 _
                                                                   (Tropic.spot_intro q5 q13 4 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q8)))
                                                                 have q65 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                   (@And.right _ _ (@Q_large _))) q10
                                                                 have q67 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                                                                 have q69 := fun (q1 : ¬countR G ≠ 0) => have q56 := (fun (q55 : ¬countR G = 0) => q1 (Iff.mpr (Iff.refl (¬countR G = 0)) q55) :); have q57 := (@Iff.mp _
                                                                   (Tropic.Good q5 false false q11) (@RTrop.eq G (countR G) 0) (Classical.byContradiction q56) :); have q58 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
                                                                   (Tropic.spot_intro q5 q13 7 q11 11 rfl rfl) (Tropic.Step.of_zero q5 q11 true q57) :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q54)
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q58 :); have q63 := (fun (q52 : ¬Tropic.Promo q5 true q8 q12) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                   (Tropic.spot_intro q5 q13 0 q12 11 rfl rfl) q52 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q60 (Tropic.Pack.spot
                                                                   (Nat.pow 11 3)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q27 q35) :); (Tropic.Lin.finish q5 q13 true q8 true (Tropic.Pack.spot (Nat.pow 11 2))
                                                                   (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                   (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                   (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))
                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q61) 0
                                                                   (@Tropic.checked q5 q13 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))) :) :);
                                                                   have q64 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63) :); have q66 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q5 q13 2 q8 11 rfl rfl) _ _
                                                                   (Tropic.spot_intro q5 q13 0 q12 11 rfl rfl) q64 q21 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                   (Tropic.spot_intro q5 q13 0 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) q51 (Tropic.Step.cmp_link _ q22 _ _ q64 q21) _
                                                                   (Tropic.Mag.plus _ _ _ _ q65 _ q66) q67 :); (Tropic.Mag.finish _ _ q68 :)
                                                                 exact Classical.byContradiction q69))]

theorem pay_room (pos : 0 < V.dim) (f : T → Throw → Level → Jog → G.R)
    (l : Legal f) :
    countR G * (room (Samples T) pos).mean (At f) =
      (room T pos).stat (fun t => ravg (fun i => Scale.sum (fun j => ravg (f t i j)))) (by have h : Legal f := l; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto Throw J))
                                                                                             (plot_proof fun i => instTestableThrow)) (plot_proof fun i => instHFiniteHFin breadth)) (plot_proof fun i => instNonemptyElThrow)) (plot_fun
        fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Scale.legal_sum J_1) (legal_auto Level J_1)) (plot_proof fun i => instSmallLevel G)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2)
        (legal_auto Jog J_2)) (plot_proof fun i => instTestableJog)) (plot_proof fun i => instHFiniteHFin skips)) (plot_proof fun i => instNonemptyElJog)) (Plot.app (Plot.app (Plot.app (h J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
        (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)))) := by
  unfold stat mean; rw [room_mass,room_mass,←mul_div_assoc,pay_at (l := by exact fun I => l I) f]

/-- Tray lab statistics: instead of uniform average over layers
normalized by expected layer mass, sum over layers normalized by ambient mass. -/
theorem pay_tray (f : T → Throw → Level → Jog → G.R) (l : Legal f) :
    z.tray.lab.mean (At f) =
      (room T pos).stat (fun t => ravg (fun i => Scale.sum (fun j => ravg (f t i j)))) (by have h : Legal f := l; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto Throw J))
                                                                                             (plot_proof fun i => instTestableThrow)) (plot_proof fun i => instHFiniteHFin breadth)) (plot_proof fun i => instNonemptyElThrow)) (plot_fun
        fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Scale.legal_sum J_1) (legal_auto Level J_1)) (plot_proof fun i => instSmallLevel G)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2)
        (legal_auto Jog J_2)) (plot_proof fun i => instTestableJog)) (plot_proof fun i => instHFiniteHFin skips)) (plot_proof fun i => instNonemptyElJog)) (Plot.app (Plot.app (Plot.app (h J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
        (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)))) := by
  have h := z.tray.rebase (At f)
  rw [z.share] at h
  refine Eq.trans ?_ (pay_room (l := by exact fun I => l I) pos f)
  rw [← h,mul_inv_cancel_left₀ (by (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1 _ _ _
                                    let q2 := countR G
                                    let q3 : (Hy ℝ) := hnatCast height
                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                    let q7 := Tropic.Step.one q6
                                    have q8 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 510000000 rfl
                                    let q9 := Q 509400000
                                    have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q9 (Q 510000000) q7) (@Iff.refl _) (Q_gap q8)
                                    have q11 := Tropic.Step.cmp_link q6 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10)
                                    let q12 := Scale.R.val (Scale.res G q3)
                                    let q13 := q3 - q12
                                    let q14 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q7) (Tropic.fork q6 2 (fun h => q9) fun h => Tropic.Op.sub q6 q3 q9))
                                                                       (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => Tropic.Step.cost q6 q9) (Tropic.fork q6 6 (fun h => Q 510000000) fun h => q12)) }
                                    have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q14 1 q7 11 rfl rfl)
                                    have q16 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Scale.v G) q9) _ q15
                                    have q17 := Tropic.spot_intro q6 q14 5 (Tropic.Step.cost q6 q9) 11 rfl rfl
                                    have q18 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Scale.v G) q9)
                                    have q19 := Tropic.Mag.marked _ _ _ _ _ q17 (Tropic.Mag.rightMark _ _ _ _ q18)
                                    have q22 := fun (q20 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _ (@Q_large _))
                                      (Tropic.Step.of_zero q6 q9 true q20)
                                    let q23 := Tropic.Step.two q6
                                    have q24 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Scale.v G) q9)
                                    have q25 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q14 2 q9 11 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q6 q9) q22 q24
                                    have q28 := Tropic.spot_intro q6 q14 3 (Tropic.Op.sub q6 q3 q9) 11 rfl rfl
                                    have q29 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 q9) (@QN_cast _))
                                    have q34 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ q28 q9 _ (Tropic.spot_intro q6 q14 2 q9 11 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 4 q3 11 rfl rfl)
                                      (@Tropic.Op.subRow q6 q3 q9)))
                                    have q36 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 q9) (@QN_cast _))
                                    have q39 := fun (q33 : ¬Tropic.Cmp q6 q23 q9 q3) => have q35 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 4 q3 11 rfl rfl) q33 :); have q37 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q35 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q28 q36) :);
                                      (Tropic.Lin.finish q6 q14 true q9 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q14 2 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                         (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q37) 0 (@Tropic.checked q6 q14 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _
                                      (@Q_large _))) :)
                                    have q42 := fun (q32 : Tropic.Good q6 true true q3) => have q40 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (QN 509400000)) q32 :);
                                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q22 q40 :)
                                    have q44 := fun (q26 : ¬Tropic.Cmp q6 q23 q3 q9) => have q27 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 2 q9 11 rfl rfl) q26 :); have q30 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q28 q29) :); have q31 := (Tropic.Lin.plus _ _ _ _ _
                                      (@Tropic.Lin.ofZero q6 q14 _ q3 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 3 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q14 2 q9 11 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 4 q3 11 rfl rfl)
                                      (@Tropic.Op.subRow q6 q3 q9))) _ q30 :); (Tropic.Lin.finish q6 q14 true q3 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q6 q14 4 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q31 0 (@Tropic.checked q6 q14 _ 11 rfl rfl) q42 :)
                                    have q45 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q22
                                    have q46 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 4 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q9 11 rfl rfl) (Classical.byContradiction q44) q45 q24
                                    have q47 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q16 _ q19) _ (Tropic.Mag.plus _ _ _ _ q25 _ q46)
                                    have q50 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 q3 11 rfl rfl) q4 q11 _ q47
                                      (@Tropic.checked q6 q14 _ 11 rfl rfl) :); have q49 := (Tropic.Mag.joinOut _ _ _ _ q48 (@Tropic.Mag.forceOut q6 q14 _ q9 q7 _ (Tropic.spot_intro q6 q14 1 q7 11 rfl rfl) _ _
                                      (@Tropic.spot_intro q6 q14 6 _ 11 rfl rfl) q10 q11 _ (@Tropic.Mag.weak q6 q14 _ _ _ _ (@Tropic.spot_intro q6 q14 6 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q6 q14 1 q7 11 rfl rfl) (@tall _ qi1)
                                      (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.leftMark q6 _ _ q9 q18)) (@Tropic.checked q6 q14 _ 11 rfl rfl)) :); (Tropic.Mag.finish _ _ q49 :)
                                    have q51 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q50)
                                    have q52 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q13) (@Iff.refl _) q51
                                    have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q6 q14 7 q12 11 rfl rfl) _ _ (Tropic.spot_intro q6 q14 4 q3 11 rfl rfl) (Tropic.Op.subRow q6 q3 q12)
                                    have q55 := Tropic.Lin.rzPlus _ _ _ q54 _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ q28 q9 _ (Tropic.spot_intro q6 q14 2 q9 11 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 4 q3 11 rfl rfl)
                                      (@Tropic.Op.subRow q6 q3 q9)))
                                    have q56 := Tropic.Step.inv_good q6 q12 ((Scale.R.val q2)⁻¹) rfl true true
                                    have q57 := Tropic.Step.inv_good q6 q12 ((Scale.R.val q2)⁻¹) rfl false false
                                    have q69 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q14 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q9 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q11
                                    have q71 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 11 2)))))) 11 rfl rfl
                                    have q73 := fun (q1 : ¬q2 ≠ 0) => have q59 := (fun (q58 : ¬q2 = 0) => q1 (Iff.mpr (Iff.refl (¬q2 = 0)) q58) :); have q60 := (@Iff.mp _ (Tropic.Good q6 false false q12) (@RTrop.eq G q2 0)
                                      (Classical.byContradiction q59) :); have q61 := (Iff.mp q56 (Tropic.Step.of_zero _ _ true (Iff.mpr q57 q60)) :); have q62 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
                                      (Tropic.spot_intro q6 q14 7 q12 11 rfl rfl) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q55) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q62 :);
                                      have q67 := (fun (q53 : ¬Tropic.Promo q6 true q9 q13) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q13 11 rfl rfl) q53 :); have q65 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q64 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q28 q36) :); (Tropic.Lin.finish q6 q14 true q9 true (Tropic.Pack.spot
                                      (Nat.pow 11 2)) (Tropic.spot_intro q6 q14 2 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                                      (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot
                                      (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q65) 0 (@Tropic.checked q6 q14 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _ (@Q_large _))) :) :);
                                      have q68 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q67) :); have q70 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q14 2 q9 11 rfl rfl) _ _
                                      (Tropic.spot_intro q6 q14 0 q13 11 rfl rfl) q68 q22 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q13 11 rfl rfl) _ _
                                      (Tropic.spot_intro q6 q14 1 q7 11 rfl rfl) q52 (Tropic.Step.cmp_link _ q23 _ _ q68 q22) _ (Tropic.Mag.plus _ _ _ _ q69 _ q70) q71 :); (Tropic.Mag.finish _ _ q72 :)
                                    exact Classical.byContradiction q73))]

theorem pay_tray_const (f : T → Throw → Level → G.R) (l : Legal f) :
    z.tray.lab.mean (At (fun t i j _ => f t i j)) =
      (room T pos).stat (fun t => ravg (fun i => Scale.sum (f t i))) (by have h : Legal f := l; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto Throw J)) (plot_proof
                                                                           fun i => instTestableThrow)) (plot_proof fun i => instHFiniteHFin breadth)) (plot_proof fun i => instNonemptyElThrow)) (plot_fun fun J_1 r x_1 a => Plot.app
        (Plot.app (Plot.app (Scale.legal_sum J_1) (legal_auto Level J_1)) (plot_proof fun i => instSmallLevel G)) (Plot.app (Plot.app (h J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
        (plot_id J_1)))) ‹Plot x_1›))) := by
  rw [pay_tray (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (l J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
                          (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                          (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) z (fun t i j _ => f t i j)]
  simp only [ravg_const]

end Stock
