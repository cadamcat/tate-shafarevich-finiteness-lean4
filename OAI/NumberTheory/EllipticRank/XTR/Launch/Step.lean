-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Rack

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

namespace Notch

def chop (x : ℝˢ) : ℝˢ := min rawRad (max x (-rawRad))
theorem legal_chop : Legal chop := by unfold chop; exact fun I => @plot_fun.{1, 0, 1, 1} I (fun i => NSA.Obj.El.{0} (fixed.{0} Real)) (fun i x => NSA.Obj.El.{0} (fixed.{0} Real)) (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0})
                                        (fun i => instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (fun i x => instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (fun i x => @min.{0} (NSA.Obj.El.{0} (fixed.{0} Real))
                                        (@instMinHy.{0} Real Real.instMin) (@hintCast.{0} Real Real.instIntCast rawRad) (@max.{0} (NSA.Obj.El.{0} (fixed.{0} Real)) (@instMaxHy.{0} Real Real.instMax) x (@Neg.neg.{0} (Hy.{0} Real)
                                        (@instNegHy.{0} Real Real.instNeg) (@hintCast.{0} Real Real.instIntCast rawRad)))) fun J r x a => @Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) fun ρ =>
                                        Real) (fun ρ => Real) (fun ρ => @min.{0} Real Real.instMin ρ.1.2 ρ.2) (fun i => Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fixed.{0} Real)
                                        (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (@hintCast.{0} Real Real.instIntCast rawRad)) (@max.{0} (NSA.Obj.El.{0} (fixed.{0} Real))
                                        (@instMaxHy.{0} Real Real.instMax) (x i) (@Neg.neg.{0} (Hy.{0} Real) (@instNegHy.{0} Real Real.instNeg) (@hintCast.{0} Real Real.instIntCast rawRad)))) (fun i => fixed.{0} Real) (fun i =>
                                        @instMinHy._proof_1.{0} Real Real.instMin (@hintCast.{0} Real Real.instIntCast rawRad) (@max.{0} (NSA.Obj.El.{0} (fixed.{0} Real)) (@instMaxHy.{0} Real Real.instMax) (x i) (@Neg.neg.{0} (Hy.{0} Real)
                                        (@instNegHy.{0} Real Real.instNeg) (@hintCast.{0} Real Real.instIntCast rawRad)))) (@Transfer.Prog.plot_push.{0, 0} J (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fun i => fixed.{0} Real)
  (fun i => Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (@hintCast.{0} Real Real.instIntCast rawRad)) (fun i => @max.{0} (NSA.Obj.El.{0} (fixed.{0} Real)) (@instMaxHy.{0} Real Real.instMax) (x i)
  (@Neg.neg.{0} (Hy.{0} Real) (@instNegHy.{0} Real Real.instNeg) (@hintCast.{0} Real Real.instIntCast rawRad))) (@legal_auto.{1, 1} (NSA.Obj.El.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real))))
  (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real)))) (NSA.instAllLegalEl.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real))))
  (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (@hintCast.{0} Real Real.instIntCast rawRad)) J) (@Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) fun ρ =>
  Real) (fun ρ => Real) (fun ρ => @max.{0} Real Real.instMax ρ.1.2 ρ.2) (fun i => Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fixed.{0} Real) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real)
  (fixed.{0} Real) Transfer.Prog.empty (x i)) (@Neg.neg.{0} (Hy.{0} Real) (@instNegHy.{0} Real Real.instNeg)
  (@hintCast.{0} Real Real.instIntCast rawRad))) (fun i => fixed.{0} Real) (fun i => @instMaxHy._proof_1.{0} Real Real.instMax (x i) (@Neg.neg.{0} (Hy.{0} Real) (@instNegHy.{0} Real Real.instNeg) (@hintCast.{0} Real Real.instIntCast rawRad))) (@Transfer.Prog.plot_push.{0, 0} J (@Sigma.{0, 0} PUnit.{1} fun ρ => Real) (fun ρ => Real) (fun i => fixed.{0} Real) (fun i => Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Real) (fixed.{0} Real) Transfer.Prog.empty (x i)) (fun i => @Neg.neg.{0} (Hy.{0} Real) (@instNegHy.{0} Real Real.instNeg) (@hintCast.{0} Real Real.instIntCast rawRad)) (@Transfer.Prog.plot_push.{0, 0} J PUnit.{1} (fun ρ => Real) (fun i => fixed.{0} Real) (fun i => Transfer.Prog.empty) x (@legal_auto.{1, 1} (NSA.Obj.El.{0} (fixed.{0} (Option.{0} Unit))) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} Unit))) (NSA.instAllLegalEl.{0} (fixed.{0} (Option.{0} Unit))) Transfer.Prog.empty J) ‹@Plot.{1, 1} J (fun i => NSA.Obj.El.{0} (fixed.{0} Real)) (internalSpace.{1} Dyn.{0}) (fun i => instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) x›) (@legal_auto.{1, 1} (NSA.Obj.El.{0} (fixed.{0} Real)) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (NSA.instAllLegalEl.{0} (fixed.{0} Real)) (@Neg.neg.{0} (Hy.{0} Real) (@instNegHy.{0} Real Real.instNeg) (@hintCast.{0} Real Real.instIntCast rawRad)) J))))
theorem chop_bound (x) : |chop x| ≤ (rawRad : ℝˢ) := by
  unfold chop; (set_option backward.isDefEq.respectTransparency false in
                let q2 := fixed ℝ
                let q3 : (Hy ℝ) := -hintCast rawRad
                let q4 := max x q3
                let q5 := min (hintCast rawRad) q4
                let q6 := |q5|
                have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q8 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                let q9 : (Hy ℝ) := hintCast (hnatCast (QN 507100000))
                let q10 := Tropic.Step.zero q8
                let q11 : (Hy ℝ) := hnatCast (QN 507100000)
                have q12 := Tropic.Op.aliasEq q8 q9 q11 (Cash.NSARules.int_nat (QN 507100000))
                let q13 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                have q14 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q13
                have q15 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 (@Eq.refl Bool true)
                let q16 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q13
                have q17 := Tropic.X.NF.scale q8 q11 q9 q16 q16 0 1 0 0 (@Eq.refl Bool true) q12 (Tropic.X.NF.atom q8 q11) q15
                have q18 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q19 := Tropic.X.NF.sub _ q10 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) _ _ (Tropic.Op.negRow q8 q9) (@Eq.refl (NSA.Obj.El q2) q10) q17 q18
                have q20 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                let q21 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                let q22 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q21
                have q23 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q22
                have q24 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q20 q23
                have q25 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q4 q3) (Tropic.X.NF.atom q8 q4) q19 q24
                let q26 := Tropic.Op.sub q8 q6 q9
                have q27 := Tropic.X.D.good _ true q26 false _ _ q25 (Tropic.Op.maxY q8 x q3)
                let q29 := Tropic.Step.two q8
                let q30 := Q 507100000
                let q31 := Tropic.Op.sub q8 q9 q5
                let q33 := Tropic.Op.sub q8 q4 q3
                have q36 := fun (q34 : Tropic.Good q8 false false q30) => @Iff.mp (0 < q30) (¬Tropic.Good q8 true true q30) (Tropic.Op.ltNot q8 q10 q30) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q30 true q34)
                have q39 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q16
                let q40 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                have q41 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q42 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q41 q39
                have q43 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q9 q5) q17 (Tropic.X.NF.atom q8 q5) q42
                have q44 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q14 rfl
                have q45 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q40
                have q46 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q45 (@Eq.refl Bool true)
                let q47 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q13
                let q48 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q40
                have q49 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q47 q48
                have q50 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q44 q46 q49
                let q53 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                let q54 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q53
                have q55 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q54
                have q56 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q41 q55
                have q57 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q6 q5) (Tropic.X.NF.atom q8 q6) (Tropic.X.NF.atom q8 q5) q56
                have q58 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q59 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                let q60 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q40
                let q61 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q40
                let q62 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q53
                have q63 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q60 q54 q61 q62 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2)
                  (Tropic.X.NF.setup q8)) q41 q58 q59
                have q65 := Tropic.X.D.good _ true q26 false _ _ q43 (Tropic.Op.minX q8 q9 q4)
                have q66 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q62
                have q67 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q61 q62 q60 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q62 q41 q66
                have q68 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q16 q62
                have q69 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q16 q60 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q61 q62) q62 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q16 q62) q67 q68
                have q70 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q18 q55
                have q71 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q6 q9) (Tropic.X.NF.atom q8 q6) q17 q70
                have q72 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q73 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q13
                have q74 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q16 q62 q73 q54 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2)
                  (Tropic.X.NF.setup q8)) q20 q72 q59
                let q82 := Tropic.Op.neg q8 q5
                have q84 := Tropic.X.NF.sub _ q10 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) _ _ (Tropic.Op.negRow q8 q5) rfl (Tropic.X.NF.atom q8 q5) q41
                have q85 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q86 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q61 q54 q60 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q54 q85 q55
                have q87 := Tropic.X.NF.sub q8 q6 q82 (Tropic.Op.sub q8 q6 q82) q54 q60 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q61 q54) (Tropic.Op.subRow q8 q6 q82) (Tropic.X.NF.atom q8 q6) q84 q86
                have q88 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q45 rfl
                have q89 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q53
                have q90 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q89 (@Eq.refl Bool true)
                let q91 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q40
                let q92 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q53
                have q93 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q91 q92
                have q94 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q88 q90 q93
                have q96 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q40 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                have q97 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q92
                have q98 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q91 q92 q48 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q92 q96 q97
                have q99 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q47 q92
                let q100 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q47 q92
                have q101 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q47 q48 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q91 q92) q92 q100 q98 q99
                have q106 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q14 rfl
                have q107 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q89 rfl
                let q108 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q53
                have q109 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q47 q108
                have q110 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q106 q107 q109
                let q111 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q30 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                have q112 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q111 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q113 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q16
                let q114 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q111
                have q115 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q114 q16 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q111) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q16 q112 q113
                have q116 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q11 q30) (Tropic.X.NF.atom q8 q11) (Tropic.X.NF.atom q8 q30) q115
                have q117 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q11 q30) (@QN_cast _))
                have q118 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q13 (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) rfl
                let q119 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q13
                have q120 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q119 q108
                have q121 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q118 q120
                let q122 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q119 q108
                have q123 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q114 q122
                have q124 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q121 q123
                have q126 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q13 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                have q127 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q53 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                have q128 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q47 q92 q119 q108 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z
                  (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q126 q127 q59
                have q129 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q114
                have q130 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q114 q122 q100 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q114 q128 q129
                have q137 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q41 q23
                have q138 := Tropic.X.NF.sub q8 q4 q5 (Tropic.Op.sub q8 q4 q5) q22 q61 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q22 q60) (Tropic.Op.subRow q8 q4 q5) (Tropic.X.NF.atom q8 q4) (Tropic.X.NF.atom q8 q5) q137
                have q139 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                let q140 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q21
                have q141 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q22 q60 q140 q61 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z
                  (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q139 q41 q59
                have q143 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q85 q58 q59
                have q146 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q60
                have q147 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q60 q62 q54 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q60 q72 q146
                have q148 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q73 q60
                have q149 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q73 q54 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q60 q62) q60 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q73 q60) q147 q148
                have q150 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q73
                have q151 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q73 q60 q61 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q73 q85 q150
                have q152 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q140 q73
                have q153 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q140 q61 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q73 q60) q73 (@Cash.Proof.node (NSA.Obj.El q2)
                  (Tropic.X.NF.setup q8) q140 q73) q151 q152
                have q155 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q156 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q140 q73 q22 q16 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z
                  (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q155 q18 q59
                have q161 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q21
                have q162 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q161 (@Eq.refl Bool true)
                let q163 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q21
                have q164 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q163 q47
                have q165 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q162 q44 q164
                have q168 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q13 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                have q169 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q73 q48
                let q170 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q73 q48
                have q171 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q47 q48 q47 q73 q170 q168 q169
                have q172 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q163 q170
                have q173 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q171 q172
                have q174 := Tropic.X.D.good _ true q30 false _ _ q138 (Tropic.Op.minY q8 q9 q4)
                have q175 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q161 rfl
                have q176 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q45 rfl
                let q177 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q21
                have q178 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q177 q91
                have q179 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q175 q176 q178
                have q180 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q177 q114
                have q181 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q91 q16
                let q182 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q177 q114
                let q183 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q16 q91
                have q184 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q182 q183
                have q185 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q180 q181 q184
                have q186 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q174 q179) (Tropic.X.D.good _ _ q30 _ _ _ q116 q117) q185
                have q187 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q21 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                have q188 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q114
                have q189 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q177 q114 q163 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q114 q187 q188
                have q190 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q18 q96 q59
                have q191 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q163 q170 q182 q183 q114 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q114 q189 q190 q129
                have q200 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q85 q66
                have q201 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q140 q62
                have q202 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q140 q61 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q60 q62) q62 (@Cash.Proof.node (NSA.Obj.El q2)
                  (Tropic.X.NF.setup q8) q140 q62) q200 q201
                have q203 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q16 q62)
                have q204 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q139 q68 q203
                have q207 := fun (q1 : ¬q6 ≤ hintCast rawRad) => have q77 := (fun (q52 : ¬Tropic.Cmp q8 q29 q26 (Tropic.Op.sub q8 q6 q5)) => have q64 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q57 q52) q63 :);
                  have q75 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q65 q64 q69) q71 q74 :); have q76 := (@Iff.mpr _ (Tropic.Good q8 true true q26) (Tropic.Op.leSub q8 q6 q9) q75 :); (q1 q76 :) :); have q80 := (fun
                  (q78 : Tropic.Good q8 false false q26) => have q79 := (@Iff.mpr _ (Tropic.Good q8 true true q26) (Tropic.Op.leSub q8 q6 q9) (Tropic.Step.of_zero _ _ true q78) :); (q1 q79 :) :); have q81 := (Tropic.Step.cmp_link _ _ _ _
                  (Classical.byContradiction q77) q80 :); have q83 := (Tropic.Step.of_zero _ (Tropic.Op.sub q8 q6 q82) true (Tropic.Op.maxComp q8 q5 q82 q81) :); have q95 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                  (Tropic.X.D.good _ _ q30 _ _ _ q87 q83) q94 :); have q104 := (fun (q102 : ¬Tropic.Good q8 true false q26) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q8 q6 q9) (@Tropic.Step.sign_cover q8 q26 q102)) :);
                  have q105 := (Tropic.X.D.good _ _ q30 _ _ _ q71 (Classical.byContradiction q104) :); have q125 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q105 q110) (Tropic.X.D.good _ _ q30 _ _ _ q116 q117) q124 :);
                  have q134 := (fun (q38 : ¬Tropic.Cmp q8 q29 q30 q31) => have q51 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q43 q38) q50 :); have q131 := (Tropic.X.D.plus q8 true q30 q100 (@Cash.Proof.node
                  (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q114 q122) q114 (Tropic.X.D.plus _ _ _ _ _ _ q51 q95 q101) q125 q130 :); have q132 := (Tropic.X.D.doneNeg _ _ _ _ _ q131 (Tropic.X.NF.atom q8 q30) q112 :); (@Iff.mp (0 < q30)
                  (¬Tropic.Good q8 true true q30) (Tropic.Op.ltNot q8 q10 q30) (@And.left _ _ (@Q_large _)) q132 :) :); have q135 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q134) q36 :);
                  have q136 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q8 q9 q4 q135) :); have q142 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q33 _ _ _ q138 q136) q141 :); have q144 := (Tropic.X.D.negate _ _ _ _ _
                  (Tropic.X.D.good _ _ q33 _ _ _ q87 q83) q143 :); have q145 := (Tropic.X.D.good _ _ q33 _ _ _ q71 (Classical.byContradiction q104) :); have q154 := (Tropic.X.D.plus _ _ _ _ _ _ q142
                  (Tropic.X.D.plus _ _ _ _ _ _ q144 q145 q149) q153 :); have q157 := (Tropic.X.D.doneNeg q8 true q33 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q140 q73) (@Cash.Proof.node (NSA.Obj.El q2)
                  (Tropic.X.NF.setup q8) q22 q16) q154 q25 q156 :); have q158 := (fun (q37 : ¬Tropic.Good q8 true true q33) => q37 q157 :); have q159 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q8 x q3)
                  (Classical.byContradiction q158) :); have q160 := (fun (q32 : Tropic.Cmp q8 q29 q30 q33) => Tropic.Step.cmp_link _ _ _ _ q32 q36 q159 :); have q166 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
                  (Tropic.X.D.small _ true _ true _ _ q25 q160) q165 :); have q195 := (fun (q28 : ¬Tropic.Cmp q8 q29 q30 q31) => have q167 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q43 q28) q50 :);
                  have q192 := (Tropic.X.D.plus q8 true q30 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q163 q170) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q182 q183) q114
                  (Tropic.X.D.plus _ _ _ _ _ _ q166 q167 q173) q186 q191 :); have q193 := (Tropic.X.D.doneNeg _ _ _ _ _ q192 (Tropic.X.NF.atom q8 q30) q112 :); (@Iff.mp (0 < q30) (¬Tropic.Good q8 true true q30) (Tropic.Op.ltNot q8 q10 q30)
                  (@And.left _ _ (@Q_large _)) q193 :) :); have q196 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q195) q36 :); have q197 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q8 q9 q4 q196) :);
                  have q198 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q26 _ _ _ q138 q197) q141 :); have q199 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q8 _ q26 _ _ _ q87 q83) q143 :);
                  have q205 := (Tropic.X.D.plus _ _ _ _ _ _ q27 (Tropic.X.D.plus _ _ _ _ _ _ q198 q199 q202) q204 :); have q206 := (@Iff.mpr _ (Tropic.Good q8 true true q26) (Tropic.Op.leSub q8 q6 q9)
                  (Tropic.X.D.doneNeg _ _ _ _ _ q205 q71 q74) :); (q1 q206 :)
                exact Classical.byContradiction q207)
theorem chop_short {x y} (h : x ≤ y) :
    chop x ≤ chop y ∧ chop y - chop x ≤ y - x := by unfold chop; (set_option backward.isDefEq.respectTransparency false in
                                                                  let q2 : (Hy ℝ) := hintCast rawRad
                                                                  let q3 := max x (-q2)
                                                                  let q4 := min q2 q3
                                                                  let q5 := max y (-q2)
                                                                  let q6 := min q2 q5
                                                                  let q7 := q6 - q4
                                                                  have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                  let q10 := Tropic.Op.sub q9 q7 (y - x)
                                                                  let q11 := Tropic.Op.sub q9 q4 q6
                                                                  let q12 := Tropic.Op.sub q9 q3 x
                                                                  let q13 : (Tropic.Basis q9) := { base := 31, env := Tropic.fork q9 9 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q3 (-q2)) fun h => -q2)
                                                                                                     (Tropic.fork q9 2 (fun h => q3) (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 q3 q4) fun h => q4))) (Tropic.fork q9 6 (Tropic.fork q9 5
                                                                                                     (fun h => Tropic.Op.sub q9 q5 (-q2)) fun h => q5) (Tropic.fork q9 7 (fun h => Tropic.Op.sub q9 q5 q6) (Tropic.fork q9 8 (fun h => q6)
                                                                                                     fun h => q7)))) (Tropic.fork q9 14 (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => y - x) fun h => x) (Tropic.fork q9 12 (fun h => y)
                                                                    (Tropic.fork q9 13 (fun h => q10) fun h => Tropic.Op.sub q9 x y))) (Tropic.fork q9 17 (Tropic.fork q9 15 (fun h => Tropic.Op.sub q9 q2 q4) (Tropic.fork q9 16 (fun h => q2)
                                                                    fun h => Tropic.Op.sub q9 q2 q6)) (Tropic.fork q9 18 (fun h => q11) (Tropic.fork q9 19 (fun h => q12) fun h => Tropic.Op.sub q9 q5 y)))) }
                                                                  have q14 := Tropic.spot_intro q9 q13 0 (Tropic.Op.sub q9 q3 (-q2)) 31 rfl rfl
                                                                  have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q9 q13 1 (-q2) 31 rfl rfl) _ _ (Tropic.spot_intro q9 q13 2 q3 31 rfl rfl) (Tropic.Op.subRow q9 q3 (-q2))
                                                                  have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q9 q13 3 _ 31 rfl rfl) _ _ (Tropic.spot_intro q9 q13 4 q4 31 rfl rfl) _ _ (Tropic.spot_intro q9 q13 2 q3 31 rfl rfl)
                                                                    (Tropic.Op.subRow q9 q3 q4)
                                                                  have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                                                  have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 5 _ 31 rfl rfl) _ _ (Tropic.spot_intro q9 q13 1 (-q2) 31 rfl rfl) q5 _
                                                                    (@Tropic.spot_intro q9 q13 6 q5 31 rfl rfl) (@Tropic.Op.subRow q9 q5 _)) _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 _ _
                                                                    (@Tropic.spot_intro q9 q13 7 _ 31 rfl rfl) q6 _ (@Tropic.spot_intro q9 q13 8 q6 31 rfl rfl) q5 _ (@Tropic.spot_intro q9 q13 6 q5 31 rfl rfl) (@Tropic.Op.subRow q9 q5 q6)))
                                                                  have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q13 10 (y - x) 31 rfl rfl) _ _ (Tropic.spot_intro q9 q13 11 x 31 rfl rfl) _ _
                                                                    (Tropic.spot_intro q9 q13 12 y 31 rfl rfl) (Tropic.Op.subRow q9 y x)
                                                                  have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 q7 _ (@Tropic.spot_intro q9 q13 9 q7 31 rfl rfl) q4 _
                                                                    (Tropic.spot_intro q9 q13 4 q4 31 rfl rfl) q6 _ (@Tropic.spot_intro q9 q13 8 q6 31 rfl rfl) (@Tropic.Op.subRow q9 q6 q4))) _ q19
                                                                  have q21 := Tropic.spot_intro q9 q13 14 (Tropic.Op.sub q9 x y) 31 rfl rfl
                                                                  have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q9 q13 12 y 31 rfl rfl) _ _ (Tropic.spot_intro q9 q13 11 x 31 rfl rfl) (Tropic.Op.subRow q9 x y)
                                                                  have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 q10 _ (@Tropic.spot_intro q9 q13 13 q10 31 rfl rfl) _ _ (Tropic.spot_intro q9 q13 10
                                                                    (y - x) 31 rfl rfl) q7 _ (@Tropic.spot_intro q9 q13 9 q7 31 rfl rfl) (@Tropic.Op.subRow q9 q7 _))) _ q22
                                                                  have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18) _ (Tropic.Lin.rzPlus _ _ _ q20 _ q23)
                                                                  let q26 := Tropic.Step.two q9
                                                                  have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 17 _ 31 rfl rfl) q6 _
                                                                    (@Tropic.spot_intro q9 q13 8 q6 31 rfl rfl) q2 _ (@Tropic.spot_intro q9 q13 16 q2 31 rfl rfl) (@Tropic.Op.subRow q9 q2 q6))) _ (@Tropic.Lin.rzNeg q9 q13 _
                                                                    (@Tropic.Lin.radd q9 q13 q7 _ (@Tropic.spot_intro q9 q13 9 q7 31 rfl rfl) q4 _ (Tropic.spot_intro q9 q13 4 q4 31 rfl rfl) q6 _ (@Tropic.spot_intro q9 q13 8 q6 31 rfl rfl)
                                                                    (@Tropic.Op.subRow q9 q6 q4)))
                                                                  have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 15 _ 31 rfl rfl) q4 _ (Tropic.spot_intro q9 q13 4 q4 31 rfl rfl) q2 _
                                                                    (@Tropic.spot_intro q9 q13 16 q2 31 rfl rfl) (@Tropic.Op.subRow q9 q2 q4)) _ q27
                                                                  have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.rzPlus q9 q13 _ q19 _ q23)
                                                                  have q32 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 x y)) (Tropic.Op.leSub q9 x y) h
                                                                  have q33 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q9 q13 17 _ 31 rfl rfl) (Tropic.Op.minX q9 q2 q5)
                                                                  have q34 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 17)) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q21 q32)
                                                                  have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q13 19 q12 31 rfl rfl) _ _ (Tropic.spot_intro q9 q13 11 x 31 rfl rfl) _ _ (Tropic.spot_intro q9 q13 2 q3 31 rfl rfl)
                                                                    (Tropic.Op.subRow q9 q3 x)
                                                                  have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q13 _ q16) _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 _ _
                                                                    (@Tropic.spot_intro q9 q13 20 _ 31 rfl rfl) y _ (Tropic.spot_intro q9 q13 12 y 31 rfl rfl) q5 _ (@Tropic.spot_intro q9 q13 6 q5 31 rfl rfl) (@Tropic.Op.subRow q9 q5 y)))
                                                                  have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 q11 _ (Tropic.spot_intro q9 q13 18 q11 31 rfl rfl) q6 _
                                                                    (@Tropic.spot_intro q9 q13 8 q6 31 rfl rfl) q4 _ (Tropic.spot_intro q9 q13 4 q4 31 rfl rfl) (@Tropic.Op.subRow q9 q4 q6))) _ q22
                                                                  have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 7 _ 31 rfl rfl) q6 _ (@Tropic.spot_intro q9 q13 8 q6 31 rfl rfl) q5 _
                                                                    (@Tropic.spot_intro q9 q13 6 q5 31 rfl rfl) (@Tropic.Op.subRow q9 q5 q6)) _ q40
                                                                  have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q38 _ q39) _ q41
                                                                  have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 7 _ 31 rfl rfl) q6 _ (@Tropic.spot_intro q9 q13 8 q6 31 rfl rfl) q5 _
                                                                    (@Tropic.spot_intro q9 q13 6 q5 31 rfl rfl) (@Tropic.Op.subRow q9 q5 q6)) _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 q11 _
                                                                    (Tropic.spot_intro q9 q13 18 q11 31 rfl rfl) q6 _ (@Tropic.spot_intro q9 q13 8 q6 31 rfl rfl) q4 _ (Tropic.spot_intro q9 q13 4 q4 31 rfl rfl) (@Tropic.Op.subRow q9 q4 q6)))
                                                                  have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 5 _ 31 rfl rfl) _ _ (Tropic.spot_intro q9 q13 1
                                                                    (-q2) 31 rfl rfl) q5 _ (@Tropic.spot_intro q9 q13 6 q5 31 rfl rfl) (@Tropic.Op.subRow q9 q5 _))) _ q47
                                                                  have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q13 _ q15 _ (@Tropic.Lin.rzNeg q9 q13 _ q16)) _ q48
                                                                  have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 17 _ 31 rfl rfl) q6 _ (@Tropic.spot_intro q9 q13 8 q6 31 rfl rfl) q2 _
                                                                    (@Tropic.spot_intro q9 q13 16 q2 31 rfl rfl) (@Tropic.Op.subRow q9 q2 q6)) _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 q11 _
                                                                    (Tropic.spot_intro q9 q13 18 q11 31 rfl rfl) q6 _ (@Tropic.spot_intro q9 q13 8 q6 31 rfl rfl) q4 _ (Tropic.spot_intro q9 q13 4 q4 31 rfl rfl) (@Tropic.Op.subRow q9 q4 q6)))
                                                                  have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 15 _ 31 rfl rfl) q4 _
                                                                    (Tropic.spot_intro q9 q13 4 q4 31 rfl rfl) q2 _ (@Tropic.spot_intro q9 q13 16 q2 31 rfl rfl) (@Tropic.Op.subRow q9 q2 q4))) _ q53
                                                                  have q55 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q9 q13 15 _ 31 rfl rfl) (Tropic.Op.minX q9 q2 q3)
                                                                  have q64 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q9 q13 5 _ 31 rfl rfl) (Tropic.Op.maxY q9 y (-q2))
                                                                  have q66 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q9 q13 3 _ 31 rfl rfl) (Tropic.Op.minY q9 q2 q3)
                                                                  have q77 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q9 q13 20 _ 31 rfl rfl) (Tropic.Op.maxX q9 y (-q2))
                                                                  have q82 := fun (q36 : ¬Tropic.Good q9 true true q11) => have q45 := (fun (q44 : Tropic.Good q9 false false q11) => q36 (Tropic.Step.of_zero _ _ true q44) :);
                                                                    have q60 := (fun (q52 : ¬Tropic.Cmp q9 q26 q11 (Tropic.Op.sub q9 q2 q6)) => have q56 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                    (@Tropic.spot_intro q9 q13 17 _ 31 rfl rfl) q52 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 15)) q55 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 31 17))) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q54) _ q57 :); (Tropic.Lin.finish q9 q13 true q11 true (Tropic.Pack.spot
                                                                    (Nat.pow 31 18)) (Tropic.spot_intro q9 q13 18 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))))) (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))))) q58 0 (@Tropic.checked q9 q13 _ 31 rfl rfl) q36 :) :);
                                                                    have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q45 :); have q62 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q9 q2 q5 q61) :);
                                                                    have q63 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q9 q13 7 _ 31 rfl rfl) q62 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 5)) q64
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q63 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 3)) q66 _ q65 :); have q69 := (fun
                                                                    (q46 : ¬Tropic.Good q9 false false q12) => have q50 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q9 x (-q2) q46) :); have q51 := (Tropic.Lin.plus _ _ _ _ _
                                                                    (Tropic.Lin.ofZero _ _ true q11 _ q49) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q14 q50) :);
                                                                    (Tropic.Lin.finish q9 q13 true q11 true (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.spot_intro q9 q13 18 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5))
                                                                    (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 31 7)))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q67) 0 (@Tropic.checked q9 q13 _ 31 rfl rfl) q36 :) :); have q71 := (fun (q43 : Tropic.Cmp q9 q26 q11 q12) =>
                                                                    Tropic.Step.cmp_link _ _ _ _ q43 q45 (Classical.byContradiction q69) :); have q72 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                    (Tropic.spot_intro q9 q13 19 q12 31 rfl rfl) q71 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) q72 (Tropic.Pack.spot
                                                                    (Nat.pow 31 3)) q66 :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q42) _ q73 :); have q80 := (fun (q37 : ¬Tropic.Cmp q9 q26 q11
                                                                    (Tropic.Op.sub q9 q5 q6)) => have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q9 q13 7 _ 31 rfl rfl) q37 :); have q76 := (Tropic.Lin.plus _ _ _ _
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q21 q32) :);
                                                                    have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 20)) q77 _ q76 :); (Tropic.Lin.finish q9 q13 true q11 true (Tropic.Pack.spot (Nat.pow 31 18))
                                                                    (Tropic.spot_intro q9 q13 18 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 31 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 8)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 12)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.spot (Nat.pow 31 3))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 31 14)))))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q78) 0 (@Tropic.checked q9 q13 _ 31 rfl rfl) q36 :) :);
                                                                    (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) q45 (Tropic.Op.minComp q9 q2 q5 q61) :)
                                                                  have q83 := @Iff.mpr _ (Tropic.Good q9 true true q11) (Tropic.Op.leSub q9 q4 q6) (Classical.byContradiction q82)
                                                                  have q94 := Tropic.Lin.ofGood _ _ true q10 false _ _ q14 (Tropic.Op.maxY q9 x (-q2))
                                                                  have q98 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q13 _ q38) _ (@Tropic.Lin.rzPlus q9 q13 _ q16 _ (@Tropic.Lin.radd q9 q13 _ _
                                                                    (@Tropic.spot_intro q9 q13 20 _ 31 rfl rfl) y _ (Tropic.spot_intro q9 q13 12 y 31 rfl rfl) q5 _ (@Tropic.spot_intro q9 q13 6 q5 31 rfl rfl) (@Tropic.Op.subRow q9 q5 y)))
                                                                  have q99 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 7 _ 31 rfl rfl) q6 _
                                                                    (@Tropic.spot_intro q9 q13 8 q6 31 rfl rfl) q5 _ (@Tropic.spot_intro q9 q13 6 q5 31 rfl rfl) (@Tropic.Op.subRow q9 q5 q6))) _ (@Tropic.Lin.rzNeg q9 q13 _
                                                                    (@Tropic.Lin.radd q9 q13 q7 _ (@Tropic.spot_intro q9 q13 9 q7 31 rfl rfl) q4 _ (Tropic.spot_intro q9 q13 4 q4 31 rfl rfl) q6 _ (@Tropic.spot_intro q9 q13 8 q6 31 rfl rfl)
                                                                    (@Tropic.Op.subRow q9 q6 q4)))
                                                                  have q100 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 q10 _ (Tropic.spot_intro q9 q13 13 q10 31 rfl rfl) _ _
                                                                    (Tropic.spot_intro q9 q13 10 (y - x) 31 rfl rfl) q7 _ (@Tropic.spot_intro q9 q13 9 q7 31 rfl rfl) (@Tropic.Op.subRow q9 q7 _)))
                                                                  have q101 := Tropic.Lin.rzPlus _ _ _ q98 _ (Tropic.Lin.rzPlus _ _ _ q99 _ q100)
                                                                  have q102 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q9 q13 19 q12 31 rfl rfl) (Tropic.Op.maxX q9 x (-q2))
                                                                  have q103 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q101) (Tropic.Pack.spot (Nat.pow 31 19)) q102
                                                                  have q105 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q9 q13 7 _ 31 rfl rfl) (Tropic.Op.minY q9 q2 q5)
                                                                  have q113 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 7)) q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q21 q32)
                                                                  have q116 := fun (q1 : ¬(q4 ≤ q6 ∧ q7 ≤ y - x)) => have q85 := (fun (q35 : Tropic.Good q9 true true q10) => have q84 := (And.intro q83 (@Iff.mpr _ _
                                                                    (@Tropic.Op.leSub q9 q7 _) q35) :); (q1 q84 :) :); have q87 := (fun (q25 : ¬Tropic.Cmp q9 q26 q10 (Tropic.Op.sub q9 q2 q4)) =>
                                                                    have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q9 q13 15 _ 31 rfl rfl) q25 :); have q31 := (Tropic.Lin.plus _ _ _ _ _
                                                                    (Tropic.Lin.ofZero _ _ true q10 _ q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q30 :); (Tropic.Lin.finish q9 q13 true q10 true (Tropic.Pack.spot
                                                                    (Nat.pow 31 13)) (Tropic.spot_intro q9 q13 13 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16)))))
                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 31 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 31 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot
                                                                    (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot
                                                                    (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 31 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q34) 0 (@Tropic.checked q9 q13 _ 31 rfl rfl) q85 :) :);
                                                                    have q90 := (fun (q88 : Tropic.Good q9 false false q10) => have q89 := (@Iff.mpr _ (Tropic.Good q9 true true q10) (Tropic.Op.leSub q9 q7 (y - x))
                                                                    (Tropic.Step.of_zero _ _ true q88) :); (q1 (And.intro q83 q89) :) :); have q91 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q87) q90 :);
                                                                    have q92 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q9 q2 q3 q91) :); have q93 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                                                                    (@Tropic.spot_intro q9 q13 3 _ 31 rfl rfl) q92 :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 0)) q94 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 31 3))) q93 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q24) _ q95 :); have q109 := (fun (q97 : ¬Tropic.Cmp q9 q26 q10
                                                                    (Tropic.Op.sub q9 q5 y)) => have q104 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q9 q13 20 _ 31 rfl rfl) q97 :); have q106 := (Tropic.Lin.plus _ _ _ _
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))) q104 (Tropic.Pack.spot (Nat.pow 31 7)) q105 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 31 3))) q93 _ q106 :); (Tropic.Lin.finish q9 q13 true q10 true (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro q9 q13 13 q10 31 rfl rfl)
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19))
                                                                    (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 31 20)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))
                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 31 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 31 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 10)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))))))) (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))
                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))) (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Lin.plus _ _ _ _ _ q103 _ q107) 0
                                                                    (@Tropic.checked q9 q13 _ 31 rfl rfl) q85 :) :); have q110 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q109) q90 :);
                                                                    have q111 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q9 y (-q2) q110) :); have q112 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                                                                    (@Tropic.spot_intro q9 q13 5 _ 31 rfl rfl) q111 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) q112 _ q113 :);
                                                                    (Tropic.Lin.finish q9 q13 true q10 true (Tropic.Pack.spot (Nat.pow 31 13)) (@Tropic.spot_intro _ _ 13 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot
                                                                       (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7))
                                                                       (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 31 11))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))))
                                                                       (Tropic.Lin.plus _ _ _ _ _ q96 _ q114) 0 (@Tropic.checked q9 q13 _ 31 rfl rfl) q85 :)
                                                                  exact Classical.byContradiction q116)

def run (x : ℝˢ) : ℝˢ :=
  max (hfloor x) ((hfloor x + 1 : ℝˢ) + skips * (x - (hfloor x + 1 : ℝˢ)))
theorem legal_run : Legal run := by unfold run; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ)
  (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌊ρ.2⌋) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) ‹Plot x›))))) (Transfer.Prog.plot_read
  ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
  ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
  ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌊ρ.2⌋)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) ‹Plot x›))))) (legal_auto 1 J)))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty ↑skips) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ =>
  ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌊ρ.2⌋) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
  (legal_auto Transfer.Prog.empty J) ‹Plot x›))))) (legal_auto 1 J))))))))))

theorem pos (x : ℝˢ) : (hfloor x : ℝˢ) ≤ x ∧ x < (hfloor x : ℝˢ) + 1 := by
  (suffices q0 : ∀ (x : ℝ), Int.cast ⌊x⌋ ≤ x ∧ x < Int.cast ⌊x⌋ + 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := @instAddHy._proof_1 ℝ Real.instAdd (hintCast (hfloor x)) 1
      have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 x) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hfloor x) _ (fun i => ⌊q2 i⌋) (@Transfer.Prog.models_empty q1) q5 :);
        have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast (hfloor x)) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hfloor x)) _ (fun i => Int.cast ⌊q2 i⌋)
        (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 q8 q3 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ q11 _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q8 (@Transfer.tr_std q1 ℝ _)) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hfloor x) + 1) _
        (fun i => Int.cast ⌊q2 i⌋ + 1) q4 q12 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q16 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q10 q14) (fun (q15 : ShelfModel.Sample) => q0
        (q2 q15)) :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q17 :)
      exact Transfer.doneClose _ _ q19); clear x; intro x); exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem range (x : ℝˢ) : (hfloor x : ℝˢ) ≤ run x ∧ run x ≤ x := by
  unfold run
  refine ⟨le_max_left .., max_le (pos x).1 ?_⟩
  have h : 0 ≤ ((skips:ℝˢ)-1) * ((hfloor x + 1 : ℝˢ)-x) := by (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 : (Hy ℝ) := hnatCast skips - 1
                                                               let q3 := hintCast (hfloor x) + 1 - x
                                                               let q4 := q2 * q3
                                                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                               let q7 := Tropic.Step.one q6
                                                               let q8 := Q 509050000
                                                               let q9 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2) fun h => q7) (Tropic.fork q6 2 (fun h => hnatCast skips) (Tropic.fork q6 3
                                                                 (fun h => Tropic.Op.sub q6 (hnatCast skips) q8) fun h => q8)) }
                                                               have q10 := Tropic.spot_intro q6 q9 2 (hnatCast skips) 11 rfl rfl
                                                               have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q9 0 q2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q9 1 q7 11 rfl rfl) _ _ q10 (Tropic.Op.subRow q6 (hnatCast skips) q7)
                                                               have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q9 _ _ (@Tropic.spot_intro q6 q9 3 _ 11 rfl rfl) q8 _ (@Tropic.spot_intro q6 q9 4 q8 11 rfl rfl) _ _ q10
                                                                 (@Tropic.Op.subRow q6 _ q8))
                                                               have q13 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
                                                               have q14 := @Iff.mp _ (¬Tropic.Cmp q6 (Tropic.Step.two q6) q8 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                               have q15 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q9 1 q7 11 rfl rfl) q14
                                                               have q16 := Tropic.Lin.plus q6 q9 true q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                 (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q15
                                                               have q20 := fun (q18 : ¬Tropic.Good q6 true false q3) => Iff.mp (Tropic.Op.ltNot q6 x (hintCast (hfloor x) + 1)) (@And.right _ _ (@pos x)) (@Iff.mpr _ _
                                                                 (@Tropic.Op.leSub q6 _ x) (@Tropic.Step.sign_cover q6 q3 q18))
                                                               have q24 := Tropic.spot_intro q6 q9 3 (Tropic.Op.sub q6 (hnatCast skips) q8) 11 rfl rfl
                                                               have q25 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q8) (@QN_cast _))
                                                               have q28 := fun (q1 : ¬0 ≤ q4) => have q22 := (fun (q17 : Tropic.Good q6 true false q2) => have q21 := (Tropic.Step.prod_sign q6 q2 q3 q4 rfl false false q17
                                                                 (Classical.byContradiction q20) :); (q1 q21 :) :); have q23 := (Tropic.Lin.ofGood _ _ true q8 true _ _ (Tropic.spot_intro q6 q9 0 q2 11 rfl rfl)
                                                                 (Tropic.Step.sign_cover _ _ q22) :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q23 (Tropic.Pack.spot (Nat.pow 11 3))
                                                                 (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q24 q25) :); (Tropic.Lin.finish q6 q9 true q8 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl)
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                                                   (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                   (Nat.pow 11 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                   (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q26) 0
                                                                                                                   (@Tropic.checked q6 q9 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q8) (@And.left _ _ (@Q_large _))) :)
                                                               exact Classical.byContradiction q28)
  linarith only [h]

set_option maxHeartbeats 4000000 in
theorem slide {x y : ℝˢ} (h : x ≤ y) :
    run x ≤ run y ∧ run y - run x ≤ skips * (y-x) := by
  by_cases e : hfloor x = hfloor y
  · unfold run
    rw [e]
    have m : (0:ℝˢ) ≤ skips * (y-x) := by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := y - x
                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                           have q5 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => x) (Tropic.fork q4 2 (fun h => y) fun h => Tropic.Op.sub q4 x y) }) 0 q2 9 rfl rfl
                                           have q6 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => x) (Tropic.fork q4 2 (fun h => y) fun h => Tropic.Op.sub q4 x y) }) 1 x 9 rfl rfl
                                           have q7 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => x) (Tropic.fork q4 2 (fun h => y) fun h => Tropic.Op.sub q4 x y) }) 2 y 9 rfl rfl
                                           have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q4 y x)
                                           have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) _ _ q7 _ _ q6 (Tropic.Op.subRow q4 x y)
                                           have q10 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                           have q11 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => x) (Tropic.fork q4 2 (fun h => y) fun h => Tropic.Op.sub q4 x y) }) 3
                                             (Tropic.Op.sub q4 x y) 9 rfl rfl
                                           have q12 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 x y)) (Tropic.Op.leSub q4 x y) h
                                           have q13 := Tropic.Lin.plus _ _ _ _ _ q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q12)
                                           have q17 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => x) (Tropic.fork q4 2 (fun h => y) fun h => Tropic.Op.sub q4 x y) }) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 9 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 1))) 9 rfl rfl
                                           have q19 := fun (q1 : ¬0 ≤ hnatCast skips * q2) => have q16 := (fun (q14 : Tropic.Good q4 true false q2) => have q15 := (Tropic.Step.prod_sign q4 (hnatCast skips) q2
                                             (hnatCast skips * q2) rfl false false (trop_hnatCast (QN 509050000)) q14 :); (q1 q15 :) :);
                                             (Tropic.Lin.finish q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => x) (Tropic.fork q4 2 (fun h => y) fun h => Tropic.Op.sub q4 x y) }) true q2 false
                                                (Tropic.Pack.spot (Nat.pow 9 0)) q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) q13 0 q17 q16 :)
                                           exact Classical.byContradiction q19)
    constructor
    · exact max_le_max le_rfl (by linarith only [m])
    rw [sub_le_iff_le_add,add_max]
    exact max_le_max (by linarith only [m]) (by linarith only)
  have g : (hfloor x + 1 : ℝˢ) ≤ hfloor y := by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 : (Hy ℝ) := hintCast (hfloor x)
                                                 let q3 := q2 + 1
                                                 let q4 : (Hy ℝ) := hintCast (hfloor y)
                                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                 let q7 := q4 + 1
                                                 let q8 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) x (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                 have q9 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 let q10 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                 let q11 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q10
                                                 have q12 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q11
                                                 have q13 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q9 q12
                                                 have q14 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 x) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 x) q13
                                                 have q15 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q2 x)) (Tropic.Op.leSub q6 q2 x) (@And.left _ _ (@Cash.NSARules.hyper_floor x))
                                                 let q16 := Tropic.Op.sub q6 q7 y
                                                 have q17 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q18 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                                                 have q19 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q9 q17 q18
                                                 have q20 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q14 q15) q19
                                                 have q21 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) y (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩)
                                                   (⟨1, 0, 0⟩) rfl
                                                 have q22 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q8)
                                                 have q23 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q21 q22
                                                 have q24 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 x y) (Tropic.X.NF.atom q6 x) (Tropic.X.NF.atom q6 y) q23
                                                 have q25 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 x y)) (Tropic.Op.leSub q6 x y) h
                                                 have q26 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q27 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q26 q21 q18
                                                 have q28 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q24 q25) q27
                                                 let q29 := Tropic.Op.sub q6 q2 q4
                                                 let q30 := Tropic.Step.one q6
                                                 let q31 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                 have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q33 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q32 q12
                                                 have q34 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q4) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q4) q33
                                                 have q35 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 let q36 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q31
                                                 have q37 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q36
                                                 have q38 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q35 q37
                                                 have q39 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q36 q11
                                                 have q40 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q38 q39
                                                 have q41 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q29 q30) q34 (Tropic.X.NF.one q6) q40
                                                 have q42 := Tropic.X.Map.gap q6 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (hfloor x) (hfloor y) rfl
                                                 have q44 := Tropic.X.Map.eq q6 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (hfloor x) (hfloor y)
                                                 let q47 := Tropic.Op.sub q6 q3 q4
                                                 let q48 := Tropic.Op.add q6 q29 q30
                                                 let q49 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                 have q50 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q36 q49
                                                 have q51 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q49 q36) q11
                                                 have q52 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q50 q51
                                                 have q53 := Tropic.X.NF.add _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) q48) q34 (Tropic.X.NF.one q6) q52
                                                 have q54 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q11 q49
                                                 have q55 := Tropic.X.NF.add _ q2 q30 q3 _ _ _ (@Eq.refl (Hy ℝ) q3) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.one q6) q54
                                                 have q56 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q49 q11
                                                 have q57 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q49
                                                 have q58 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q32 q57
                                                 have q59 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q58 q56
                                                 have q60 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 q4) q55 (Tropic.X.NF.atom q6 q4) q59
                                                 let q78 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) y (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                                 have q79 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q78 q11
                                                 let q80 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                 have q81 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q8) q80
                                                 let q82 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q80 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q8)
                                                 have q83 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q82 q36
                                                 have q84 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q81 q83
                                                 have q85 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q82 q36) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q11 q78)
                                                 have q86 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q84 q79 q85
                                                 have q87 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q80
                                                 have q88 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q26 q87
                                                 have q89 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q80 q36
                                                 let q90 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q80 q36
                                                 have q91 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q82 q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q8) q80 q90 q88 q89
                                                 have q92 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q93 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q78
                                                 have q94 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q92 q93
                                                 have q95 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q90 q78
                                                 have q96 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q91 q94 q95
                                                 let q98 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q31
                                                 have q99 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q98 q49
                                                 have q100 := Tropic.X.NF.add _ q4 q30 q7 _ _ _ (@Eq.refl (Hy ℝ) q7) (Tropic.X.NF.atom q6 q4) (Tropic.X.NF.one q6) q99
                                                 let q101 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q49 q98
                                                 have q102 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q101
                                                 have q103 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q21 q102
                                                 have q104 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 y) q100 (Tropic.X.NF.atom q6 y) q103
                                                 have q105 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q35 q32 q18
                                                 have q106 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) y (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩)
                                                   (⟨0, 1, 0⟩) rfl
                                                 have q107 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q90 q78 q101 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) y
                                                   (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ)
                                                   (Tropic.X.NF.setup q6)) q105 q106 q18
                                                 have q110 := fun (q1 : ¬q3 ≤ q4) => have q63 := (fun (q46 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q47 q48) => have q61 := (Tropic.X.D.donePos _ _ _ _
                                                   (Tropic.X.D.small _ false _ false _ _ q53 q46) q60 :); have q62 := (@Iff.mpr _ (Tropic.Good q6 true true q47) (Tropic.Op.leSub q6 q3 q4) (Tropic.Step.of_zero _ _ true q61) :);
                                                   (q1 q62 :) :); have q66 := (fun (q64 : Tropic.Good q6 false false q47) => have q65 := (@Iff.mpr _ (Tropic.Good q6 true true q47) (Tropic.Op.leSub q6 q3 q4)
                                                   (Tropic.Step.of_zero _ _ true q64) :); (q1 q65 :) :); have q69 := (fun (q67 : ¬Tropic.Good q6 true false q47) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q6 q3 q4)
                                                   (@Tropic.Step.sign_cover q6 q47 q67)) :); have q70 := (Tropic.X.D.good _ _ q48 _ _ _ q60 (Classical.byContradiction q69) :); have q73 := (fun (q45 : ¬Tropic.Good q6 true false q29) =>
                                                   have q71 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q70 q53) (Tropic.X.Gap.neg _ _ q42 q45) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q66 q71 :) :);
                                                   have q76 := (fun (q43 : Tropic.Good q6 true true q29) => have q74 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q73) q43 :); have q75 := (@Iff.mpr _
                                                   (Tropic.Good q6 false false q29) q44 q74 :); (Iff.mp (Iff.refl (¬hfloor x = hfloor y)) e q75 :) :); have q77 := (Tropic.X.D.good _ true q16 false _ _ q41 (Tropic.X.Gap.pos _ _ q42 q76) :);
                                                   have q97 := (Tropic.X.D.plus _ _ _ _ _ _ q20 (Tropic.X.D.plus _ _ _ _ _ _ q28 q77 q86) q96 :); have q108 := (@Iff.mpr _ (Tropic.Good q6 true true q16) (Tropic.Op.leSub q6 q7 y)
                                                   (Tropic.X.D.doneNeg _ _ _ _ _ q97 q104 q107) :); (Iff.mp (Tropic.Op.ltNot q6 y q7) (@And.right _ _ (@Cash.NSARules.hyper_floor y)) q108 :)
                                                 exact Classical.byContradiction q110)
  constructor
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Tropic.Op.sub q3 (run x) (run y)
     let q5 : (Hy ℝ) := hintCast (hfloor x) + 1
     let q6 := Tropic.Op.sub q3 q5 x
     let q7 := Tropic.Op.sub q3 (run x) x
     let q8 : (Hy ℝ) := hintCast (hfloor y)
     let q9 := Tropic.Op.sub q3 q8 (run y)
     let q10 := Tropic.Op.sub q3 q5 q8
     let q11 : (Tropic.Basis q3) := { base := 21, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => run y) (Tropic.fork q3 2 (fun h => run x) (Tropic.fork q3 3 (fun h => q6) fun h => x))) (Tropic.fork q3 6
       (Tropic.fork q3 5 (fun h => q5) fun h => q7) (Tropic.fork q3 7 (fun h => q9) (Tropic.fork q3 8 (fun h => q8) fun h => q10))) }
     have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 0 q4 21 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 (run y) 21 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 (run x) 21 rfl rfl) (Tropic.Op.subRow q3 (run x) (run y))
     have q13 := Tropic.Lin.radd q3 q11 q6 (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q3 q11 3 q6 21 rfl rfl) x (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q3 q11 4 x 21 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 21 5))
       (Tropic.spot_intro q3 q11 5 q5 21 rfl rfl) (Tropic.Op.subRow q3 q5 x)
     have q14 := Tropic.Lin.rzNeg q3 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) q13
     have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q14
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 6 q7 21 rfl rfl) _ _ (Tropic.spot_intro q3 q11 4 x 21 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 (run x) 21 rfl rfl) (Tropic.Op.subRow q3 (run x) x)
     have q17 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzPlus q3 q11 _ (@Tropic.Lin.radd q3 q11 q9 _ (@Tropic.spot_intro q3 q11 7 q9 21 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 (run y) 21 rfl rfl) q8 _
       (@Tropic.spot_intro q3 q11 8 q8 21 rfl rfl) (@Tropic.Op.subRow q3 q8 _)) _ (@Tropic.Lin.radd q3 q11 q10 _ (@Tropic.spot_intro q3 q11 9 q10 21 rfl rfl) q8 _ (@Tropic.spot_intro q3 q11 8 q8 21 rfl rfl) q5 _
       (Tropic.spot_intro q3 q11 5 q5 21 rfl rfl) (@Tropic.Op.subRow q3 q5 q8)))
     have q18 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)
     have q21 := fun (q19 : ¬Tropic.Good q3 true false q6) => Iff.mp (Tropic.Op.ltNot q3 x q5) (@And.right _ _ (@pos x)) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q5 x) (@Tropic.Step.sign_cover q3 q6 q19))
     have q22 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q3 q11 3 q6 21 rfl rfl) (Classical.byContradiction q21)
     have q23 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.spot (Nat.pow 21 3)) q22
     have q24 := @Iff.mp _ (Tropic.Good q3 true true q7) (Tropic.Op.leSub q3 (run x) x) (And.right (range x))
     have q25 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q3 q11 6 q7 21 rfl rfl) q24
     have q26 := @Iff.mp _ (Tropic.Good q3 true true q9) (Tropic.Op.leSub q3 q8 (run y)) (And.left (range y))
     have q27 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q3 q11 7 q9 21 rfl rfl) q26
     have q28 := @Iff.mp _ (Tropic.Good q3 true true q10) (Tropic.Op.leSub q3 q5 q8) g
     have q29 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q3 q11 9 q10 21 rfl rfl) q28
     have q30 := Tropic.Lin.plus q3 q11 true q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q29
     have q31 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q25 _ q30
     have q35 := fun (q1 : ¬run x ≤ run y) => have q33 := (fun (q32 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q32) :);
       (Tropic.Lin.finish q3 q11 true q4 true (Tropic.Pack.spot (Nat.pow 21 0)) (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
          (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))))) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q31) 0
          (@Tropic.checked q3 q11 _ 21 rfl rfl) q33 :)
     exact Classical.byContradiction q35)
  apply le_trans (sub_le_sub_right (range y).2 _)
  have t : (hfloor x + 1 : ℝˢ) + skips * (x - (hfloor x + 1 : ℝˢ)) ≤ run x :=
    le_max_right ..
  have m : 0 ≤ ((skips:ℝˢ)-1) * (y - (hfloor x + 1 : ℝˢ)) := by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 : (Hy ℝ) := hnatCast skips
                                                                 let q3 := q2 - 1
                                                                 let q4 : (Hy ℝ) := hintCast (hfloor x) + 1
                                                                 let q5 := y - q4
                                                                 let q6 := q3 * q5
                                                                 have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                 let q10 := Tropic.Step.one q9
                                                                 have q12 := fun (q7 : Tropic.Good q9 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                                                                 let q14 := Tropic.Step.two q9
                                                                 let q15 := Q 509050000
                                                                 let q16 : (Hy ℝ) := hintCast (hfloor y)
                                                                 let q17 := Tropic.Op.sub q9 q16 y
                                                                 let q18 := Tropic.Op.sub q9 q4 q16
                                                                 let q19 : (Tropic.Basis q9) := { base := 13, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => q15) (Tropic.fork q9 2 (fun h => q2)
                                                                                                    (Tropic.fork q9 3 (fun h => Tropic.Op.sub q9 q2 q15) fun h => q3))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => q5) (Tropic.fork q9 6
                                                                   (fun h => q4) fun h => y)) (Tropic.fork q9 8 (fun h => q17) (Tropic.fork q9 9 (fun h => q16) fun h => q18))) }
                                                                 have q20 := Tropic.spot_intro q9 q19 3 (Tropic.Op.sub q9 q2 q15) 13 rfl rfl
                                                                 have q21 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro q9 q19 1 q15 13 rfl rfl) _ _ (Tropic.spot_intro q9 q19 2 q2 13 rfl rfl) (Tropic.Op.subRow q9 q2 q15)
                                                                 have q22 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzNeg _ _ _ q21)
                                                                 have q24 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q2 q15) (@QN_cast _))
                                                                 have q27 := fun (q13 : ¬Tropic.Cmp q9 q14 q15 q2) => have q23 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q19 2 q2 13 rfl rfl) q13 :);
                                                                   have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q23 (Tropic.Pack.spot (Nat.pow 13 3))
                                                                   (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q20 q24) :); (Tropic.Lin.finish q9 q19 true q15 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro q9 _ 1 q15 13 rfl rfl)
                                                                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                                                                                                                      (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus
                                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.spot (Nat.pow 13 3))))
                                                                                                                      (Tropic.Lin.plus _ _ _ _ _ q22 _ q25) 0 (@Tropic.checked q9 q19 _ 13 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ q15)
                                                                   (@And.left _ _ (@Q_large _))) :)
                                                                 have q30 := fun (q28 : Tropic.Good q9 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q9 true true q15) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q15) (@And.left _ _
                                                                   (@Q_large _)) (Tropic.Step.of_zero q9 q15 true q28)
                                                                 have q31 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 1 q15 13 rfl rfl) _ _ (Tropic.spot_intro q9 q19 2 q2 13 rfl rfl) (Classical.byContradiction q27) q30
                                                                   (Tropic.Mag.rootMark q9 q14)
                                                                 have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q19 5 q5 13 rfl rfl) _ _ (Tropic.spot_intro q9 q19 6 q4 13 rfl rfl) _ _ (Tropic.spot_intro q9 q19 7 y 13 rfl rfl)
                                                                   (Tropic.Op.subRow q9 y q4)
                                                                 have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzPlus q9 q19 _ (@Tropic.Lin.radd q9 q19 q17 _ (@Tropic.spot_intro q9 q19 8 q17 13 rfl rfl) y _
                                                                   (Tropic.spot_intro q9 q19 7 y 13 rfl rfl) q16 _ (@Tropic.spot_intro q9 q19 9 q16 13 rfl rfl) (@Tropic.Op.subRow q9 q16 y)) _ (@Tropic.Lin.radd q9 q19 q18 _
                                                                   (@Tropic.spot_intro q9 q19 10 q18 13 rfl rfl) q16 _ (@Tropic.spot_intro q9 q19 9 q16 13 rfl rfl) q4 _ (Tropic.spot_intro q9 q19 6 q4 13 rfl rfl)
                                                                   (@Tropic.Op.subRow q9 q4 q16)))
                                                                 have q38 := @Iff.mp _ (Tropic.Good q9 true true q17) (Tropic.Op.leSub q9 q16 y) (@And.left _ _ (@pos y))
                                                                 have q39 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q9 q19 8 q17 13 rfl rfl) q38
                                                                 have q40 := @Iff.mp _ (Tropic.Good q9 true true q18) (Tropic.Op.leSub q9 q4 q16) g
                                                                 have q41 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q9 q19 10 q18 13 rfl rfl) q40
                                                                 have q42 := Tropic.Lin.plus q9 q19 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))) q41
                                                                 have q43 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q37) _ q42
                                                                 have q45 := fun (q35 : ¬Tropic.Good q9 true false q5) => Tropic.Lin.finish q9 q19 true q5 false (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q9 q19 5 q5 13 rfl rfl)
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 7)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 9)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 13 10))))) q43 0 (@Tropic.checked q9 q19 _ 13 rfl rfl) q35
                                                                 have q54 := fun (q51 : Tropic.Good q9 true true q2) => have q52 := (Tropic.Step.sign_zero q9 q2 (trop_hnatCast (QN 509050000)) q51 :);
                                                                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q30 q52 :)
                                                                 have q57 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q30
                                                                 have q59 := @Iff.mp _ (¬Tropic.Cmp q9 q14 q15 q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                 have q60 := Tropic.checked q9 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                                                                 have q62 := fun (q1 : ¬0 ≤ q6) => have q47 := (fun (q34 : Tropic.Good q9 true false q3) => have q46 := (Tropic.Step.prod_sign q9 q3 q5 q6 rfl false false q34
                                                                   (Classical.byContradiction q45) :); (q1 q46 :) :); have q48 := (Tropic.Lin.ofGood _ _ true q2 true _ _ (Tropic.spot_intro q9 q19 4 q3 13 rfl rfl)
                                                                   (Tropic.Step.sign_cover _ _ q47) :); have q56 := (fun (q32 : ¬Tropic.Cmp q9 q14 q2 q10) => have q33 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                   (Tropic.spot_intro q9 q19 0 q10 13 rfl rfl) q32 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q33 (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 13 4))) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q19 _ q2 _ (@Tropic.Lin.radd q9 q19 q3 _
                                                                   (@Tropic.spot_intro q9 q19 4 q3 13 rfl rfl) q10 _ (Tropic.spot_intro q9 q19 0 q10 13 rfl rfl) q2 _ (Tropic.spot_intro q9 q19 2 q2 13 rfl rfl)
                                                                   (@Tropic.Op.subRow q9 q2 q10))) _ q49 :); (Tropic.Lin.finish q9 q19 true q2 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q9 q19 2 q2 13 rfl rfl)
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q50 0
                                                                   (@Tropic.checked q9 q19 _ 13 rfl rfl) q54 :) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 2 q2 13 rfl rfl) _ _
                                                                   (Tropic.spot_intro q9 q19 0 q10 13 rfl rfl) (Classical.byContradiction q56) q57 (Tropic.Mag.rootMark q9 q14) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                   (Tropic.spot_intro q9 q19 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q9 q19 1 q15 13 rfl rfl) q59 q12 _ (Tropic.Mag.plus _ _ _ _ q31 _ q58) q60 :);
                                                                   (Tropic.Mag.finish _ _ q61 :)
                                                                 exact Classical.byContradiction q62)
  linarith only [t,m]

theorem step {x y : ℝˢ} (h : y = x + (skips:ℝˢ)⁻¹) : run x ≤ hfloor y := by
  by_cases e : hfloor x = hfloor y
  · subst y
    rw [← e,run,max_le_iff]
    refine ⟨le_rfl,?_⟩
    have t := (pos (x + (skips:ℝˢ)⁻¹)).2
    rw [← e] at t
    rw [← le_sub_iff_add_le', ← le_div_iff₀' (by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := Q 509050000
                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                  have q5 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast skips) q2) (Tropic.fork q4 1 (fun h => q2) fun h => hnatCast skips) }) 0
                                                    (Tropic.Op.sub q4 (hnatCast skips) q2) 7 rfl rfl
                                                  have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast skips) q2) (Tropic.fork q4 1 (fun h => q2) fun h =>
                                                    hnatCast skips) }) 1 q2 7 rfl rfl
                                                  have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast skips) q2) (Tropic.fork q4 1 (fun h => q2) fun h => hnatCast skips) }) 2
                                                    (hnatCast skips) 7 rfl rfl
                                                  have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q4 (hnatCast skips) q2)
                                                  have q9 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q8)
                                                  have q13 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q2) (@QN_cast _))
                                                  have q16 := fun (q1 : @Not (@LT.lt (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast skips))) => have q11 := (fun (q10 : ¬Tropic.Good q4 true true (hnatCast skips)) => q1 (@Iff.mpr _ _
                                                    (@Tropic.Op.ltNot q4 _ _) q10) :); have q12 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q7 (Classical.byContradiction q11) :); have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 7 2))) q12 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q5 q13) :);
                                                    (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (hnatCast skips) q2) (Tropic.fork q4 1 (fun h => q2) fun h => hnatCast skips) }) true q2 true
                                                       (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                       (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot
                                                       (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q9 _ q14) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q2) (@And.left _ _ (@Q_large _))) :)
                                                  exact Classical.byContradiction q16)), show (hfloor x : ℝˢ) - (hfloor x + 1 : ℝˢ) = -1 by ring, neg_div, one_div]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hintCast (hfloor x) + 1
     let q3 := x - q2
     let q4 : (Hy ℝ) := hnatCast skips
     let q5 := -q4⁻¹
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.zero q7
     let q9 := Tropic.Op.sub q7 q3 q5
     let q10 := Tropic.Op.sub q7 q2 (x + q4⁻¹)
     let q11 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q3) fun h => q2) (Tropic.fork q7 2 (fun h => x) fun h => q5)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q4⁻¹)
       fun h => q8) (Tropic.fork q7 6 (fun h => q9) (Tropic.fork q7 7 (fun h => x + q4⁻¹) fun h => q10))) }
     have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q11 0 q3 19 rfl rfl) _ _ (Tropic.spot_intro q7 q11 1 q2 19 rfl rfl) _ _ (Tropic.spot_intro q7 q11 2 x 19 rfl rfl) (Tropic.Op.subRow q7 x q2)
     have q13 := Tropic.Lin.radd q7 q11 q5 (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q7 q11 3 q5 19 rfl rfl) (q4⁻¹) (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q7 q11 4 (q4⁻¹) 19 rfl rfl) q8 (Tropic.Pack.spot
       (Nat.pow 19 5)) (Tropic.spot_intro q7 q11 5 q8 19 rfl rfl) (Tropic.Op.negRow q7 (q4⁻¹))
     have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
     have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 x _ (Tropic.spot_intro q7 q11 2 x 19 rfl rfl) _ _ (Tropic.spot_intro q7 q11 4 (q4⁻¹) 19 rfl rfl) _ _
       (@Tropic.spot_intro q7 q11 7 _ 19 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q10 _ (@Tropic.spot_intro q7 q11 8 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q11 7 _ 19 rfl rfl) q2 _
       (Tropic.spot_intro q7 q11 1 q2 19 rfl rfl) (@Tropic.Op.subRow q7 q2 _)))
     have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q11 _ (@Tropic.Lin.radd q7 q11 q9 _ (@Tropic.spot_intro q7 q11 6 q9 19 rfl rfl) q5 _ (Tropic.spot_intro q7 q11 3 q5 19 rfl rfl) q3 _ (Tropic.spot_intro q7 q11 0 q3 19 rfl rfl)
       (@Tropic.Op.subRow q7 q3 q5))) _ q15
     have q17 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
     have q18 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8)
     have q19 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q11 5 q8 19 rfl rfl) q18
     have q22 := fun (q20 : ¬Tropic.Good q7 true false q10) => Iff.mp (Tropic.Op.ltNot q7 (x + q4⁻¹) q2) t (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q2 _) (@Tropic.Step.sign_cover q7 q10 q20))
     have q23 := Tropic.Lin.ofGood q7 q11 true q9 false q10 (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q7 q11 8 q10 19 rfl rfl) (Classical.byContradiction q22)
     have q24 := Tropic.Lin.plus q7 q11 true q9 (Tropic.Pack.spot (Nat.pow 19 5)) q19 (Tropic.Pack.spot (Nat.pow 19 8)) q23
     have q29 := fun (q1 : ¬q3 ≤ q5) => have q27 := (fun (q25 : Tropic.Good q7 true true q9) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q3 q5) q25) :);
       (Tropic.Lin.finish q7 q11 true q9 true (Tropic.Pack.spot (Nat.pow 19 6)) (@Tropic.spot_intro _ _ 6 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 19 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))))) (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q24) 0 (@Tropic.checked q7 q11 _ 19 rfl rfl) q27 :)
     exact Classical.byContradiction q29)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := fixed ℝ
   let q3 : (Hy ℝ) := hintCast (hfloor y)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := q3 + 1
   let q7 : (Hy ℝ) := hintCast (hfloor x)
   let q8 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
   have q9 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q10 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
   let q11 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q10
   have q12 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q11
   have q13 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q9 q12
   have q14 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q7 x) (Tropic.X.NF.atom q5 q7) (Tropic.X.NF.atom q5 x) q13
   have q15 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q7 x)) (Tropic.Op.leSub q5 q7 x) (@And.left _ _ (@Cash.NSARules.hyper_floor x))
   let q16 := Tropic.Op.sub q5 q6 y
   have q17 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
   have q19 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q17 q9 q18
   have q20 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q14 q15) q19
   let q21 : (Hy ℝ) := (hnatCast skips)⁻¹
   have q22 := Tropic.Step.inv_good q5 (hnatCast (QN 509050000)) q21 rfl true false
   have q23 := Iff.mpr q22 (Cash.NSARules.nat_nonneg (QN 509050000))
   have q24 := Tropic.X.D.good _ _ q16 _ _ _ (Tropic.X.NF.atom q5 q21) q23
   let q25 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q8
   let q26 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
   let q27 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q26
   have q28 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q25 q27
   let q29 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q10
   let q30 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q27 q25
   have q31 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q29 q30
   have q32 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q28 q31
   have q33 := Tropic.X.NF.add q5 x q21 (x + q21) q25 q27 q30 rfl (Tropic.X.NF.atom q5 x) (Tropic.X.NF.atom q5 q21) q28
   have q34 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q35 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) y (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5)))
   have q36 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q35
   have q37 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q9 q36
   have q38 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q34 q37 q36
   have q39 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 y (x + q21)) (Tropic.X.NF.atom q5 y) q33 q38
   have q40 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 y _) h)
   let q41 := Tropic.Op.sub q5 q7 q3
   let q42 := Tropic.Step.one q5
   let q43 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
   have q44 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q45 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q44 q12
   have q46 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q7 q3) (Tropic.X.NF.atom q5 q7) (Tropic.X.NF.atom q5 q3) q45
   have q47 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q48 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q11
   let q49 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
   let q50 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
   have q51 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q49 q11 q50 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q5)) q11 q47 q48
   let q52 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q43
   have q53 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q11 q52
   have q54 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q51 q53
   have q55 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q41 q42) q46 (Tropic.X.NF.one q5) q54
   have q57 := Tropic.X.Map.gap q5 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (hfloor x) (hfloor y) rfl
   have q61 := fun (q59 : Tropic.Good q5 false false q41) => Iff.mp (Iff.refl (¬hfloor x = hfloor y)) e (@Iff.mpr _ _ (@Tropic.X.Map.eq q5 _ _ _ _) q59)
   let q63 := Q 509050000
   have q65 := fun (q62 : Tropic.Good q5 false false q63) => @Iff.mp (0 < q63) (¬Tropic.Good q5 true true q63) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q63) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q63 true q62)
   let q68 := q7 + 1
   have q70 := fun (q67 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q68 x)) => Iff.mp (Tropic.Op.ltNot q5 x q68) (@And.right _ _ (@Cash.NSARules.hyper_floor x)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q68 x)
     (@Tropic.Step.sign_cover q5 _ q67))
   have q71 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q11 q50
   have q72 := Tropic.X.NF.add _ q7 q42 q68 _ _ _ (@Eq.refl (NSA.Obj.El q2) q68) (Tropic.X.NF.atom q5 q7) (Tropic.X.NF.one q5) q71
   let q73 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q50 q11
   have q74 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q73
   have q75 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q9 q74
   have q76 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q68 x) q72 (Tropic.X.NF.atom q5 x) q75
   let q77 := Tropic.Op.sub q5 (run x) q3
   have q78 := Tropic.X.D.good _ _ q77 _ _ _ q76 (Classical.byContradiction q70)
   let q79 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (run x) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))
   let q80 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q79
   have q81 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q80
   have q82 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q9 q81
   have q83 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (run x) x) (Tropic.X.NF.atom q5 (run x)) (Tropic.X.NF.atom q5 x) q82
   have q84 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (run x) x)) (Tropic.Op.leSub q5 (run x) x) (And.right (range x))
   have q85 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q86 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q85 q9 q18
   have q87 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q77 _ _ _ q83 q84) q86
   have q88 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.add q5 q41 q42)
   have q89 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q73 q52
   have q90 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q11 q52 q50 q73 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q73 q52) q71 q89
   have q91 := Tropic.X.NF.add _ _ _ _ _ _ _ q88 q46 (Tropic.X.NF.one q5) q90
   have q93 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q94 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q93 q17 q18
   let q95 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q49 q29
   let q96 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q43
   have q97 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q73 q52 q95 q96 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q2)
     (Tropic.X.NF.setup q5)) q94 q44 q18
   let q98 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q79
   let q99 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q98 q25
   let q100 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q95 q96
   have q101 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q99 q100
   have q103 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q96
   have q104 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q95 q96 q73 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q5)) q96 q94 q103
   have q105 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q98
   have q106 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q9 q105
   have q107 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q96 q98
   have q108 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q73 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q8) q100 q99 q96 q98 (@Cash.Proof.node (NSA.Obj.El q2)
     (Tropic.X.NF.setup q5) q96 q98) q104 q106 q107
   have q109 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q110 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q111 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q109 q110 q18
   have q112 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q80
   have q113 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q44 q112
   have q114 := Tropic.X.NF.sub q5 (run x) q3 q77 q80 q96 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q52 q80) (Tropic.Op.subRow q5 (run x) q3) (Tropic.X.NF.atom q5 (run x)) (Tropic.X.NF.atom q5 q3) q113
   have q120 := fun (q118 : ¬Tropic.Good q5 true false q63) => @Iff.mp (0 < q63) (¬Tropic.Good q5 true true q63) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q63) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q118)
   let q126 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q49 q11
   have q127 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q26) (@Cash.Proof.node (NSA.Obj.El q2)
     (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q8) q35)) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q126 q52)
   have q129 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q130 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q49
   have q131 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q129 q130
   have q132 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q49 q52
   let q133 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q49 q52
   have q134 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q126 q52 q29 q49 q133 q131 q132
   have q135 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q136 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q137 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q136 q36
   have q138 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q135 q137 q36
   have q139 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q133 q35
   have q140 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q134 q138 q139
   have q142 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q96 q50
   have q143 := Tropic.X.NF.add _ q3 q42 q6 _ _ _ (@Eq.refl (NSA.Obj.El q2) q6) (Tropic.X.NF.atom q5 q3) (Tropic.X.NF.one q5) q142
   have q144 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) y (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q145 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q50 q96
   have q146 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q145
   have q147 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q144 q146
   have q148 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q6 y) q143 (Tropic.X.NF.atom q5 y) q147
   have q149 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q47 q44 q18
   have q150 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) y (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q151 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q5) q133 q35 q145 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q5) y (nat_lit 1)
     (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q5)))) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q2)
     (Tropic.X.NF.setup q5)) q149 q150 q18
   have q154 := fun (q1 : ¬run x ≤ q3) => have q117 := (fun (q66 : ¬Tropic.Good q5 true false q41) => have q92 := (Tropic.X.D.good _ true q77 true _ _ q91 (Tropic.X.Gap.neg _ _ q57 q66) :); have q102 := (Tropic.X.D.plus _ _ _ _ _ _ q87
     (Tropic.X.D.negate _ _ _ _ _ q92 q97) q101 :); have q115 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q78 q102 q108) q114 q111 :); have q116 := (@Iff.mpr _ (Tropic.Good q5 true true q77) (Tropic.Op.leSub q5
     (run x) q3) q115 :); (q1 q116 :) :); have q121 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q117) (Classical.byContradiction q120) :); have q123 := (fun (q58 : Tropic.Good q5 true true q41) =>
     have q122 := (Tropic.Step.sign_zero _ _ q121 (@Tropic.Step.prod_sign q5 q41 q63 _ rfl _ _ q58 (Classical.byContradiction q120)) :); (Tropic.Step.prod_nz _ _ _ _ rfl q61 q65 q122 :) :); have q125 := (fun (q56 : Tropic.Promo q5 false q16
     (Tropic.Op.sub q5 q41 q42)) => Tropic.Step.promo_sign _ _ _ _ q56 (Tropic.X.Gap.pos _ _ q57 q123) :); have q128 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q39 q40) (Tropic.X.D.lack _ _ _ _ _ q55 q125) q127 :);
     have q141 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q20 q24 q32) q128 q140 :); have q152 := (@Iff.mpr _ (Tropic.Good q5 true true q16) (Tropic.Op.leSub q5 q6 y) (Tropic.X.D.doneNeg _ _ _ _ _ q141 q148 q151) :);
     (Iff.mp (Tropic.Op.ltNot q5 y q6) (@And.right _ _ (@Cash.NSARules.hyper_floor y)) q152 :)
   exact Classical.byContradiction q154)

/-- One jog-stride increase in hard quantizer covers hard/soft error. -/
theorem pay {x y : ℝˢ} (h : K*y = K*x + (skips:ℝˢ)⁻¹) :
    (chop (hfloor (K*x)) - chop (run (K*x)))^2 ≤
      chop (hfloor (K*y)) - chop (hfloor (K*x)) := by
  obtain ⟨l,b⟩ := chop_short (range (K*x)).1
  rw [← neg_sq, neg_sub, sq]
  apply le_trans (mul_le_of_le_one_left (sub_nonneg.mpr l) (by (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 := K * x
                                                                let q3 := run q2
                                                                let q4 : (Hy ℝ) := hintCast (hfloor q2)
                                                                let q5 := chop q3 - chop q4
                                                                have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                let q8 := Tropic.Step.one q7
                                                                let q9 := Tropic.Op.sub q7 q5 q8
                                                                let q10 := q4 + 1
                                                                let q11 := Tropic.Op.sub q7 q10 q2
                                                                let q12 := Tropic.Op.sub q7 q3 q2
                                                                let q13 := Tropic.Op.sub q7 q5 (q3 - q4)
                                                                let q14 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q8) (Tropic.fork q7 2 (fun h => q5)
                                                                                                   (Tropic.fork q7 3 (fun h => q4) fun h => q10))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q11) (Tropic.fork q7 6 (fun h => q2) fun h =>
                                                                  q12)) (Tropic.fork q7 8 (fun h => q3) (Tropic.fork q7 9 (fun h => q3 - q4) fun h => q13))) }
                                                                have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 3 q4 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 4 q10 23 rfl rfl)
                                                                  (@Eq.refl (NSA.Obj.El (fixed ℝ)) q10)
                                                                have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 5 q11 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 6 q2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 4 q10 23 rfl rfl)
                                                                  (Tropic.Op.subRow q7 q10 q2)
                                                                have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                                have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 0 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 2 q5 23 rfl rfl)
                                                                  (Tropic.Op.subRow q7 q5 q8)
                                                                have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q17
                                                                have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 7 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 6 q2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 8 q3 23 rfl rfl)
                                                                  (Tropic.Op.subRow q7 q3 q2)
                                                                have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 9 _ 23 rfl rfl) q4 _
                                                                  (Tropic.spot_intro q7 q14 3 q4 23 rfl rfl) q3 _ (Tropic.spot_intro q7 q14 8 q3 23 rfl rfl) (@Tropic.Op.subRow q7 q3 q4))) _ (@Tropic.Lin.radd q7 q14 q13 _
                                                                  (@Tropic.spot_intro q7 q14 10 q13 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 9 _ 23 rfl rfl) q5 _ (Tropic.spot_intro q7 q14 2 q5 23 rfl rfl) (@Tropic.Op.subRow q7 q5 _))
                                                                have q22 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
                                                                have q25 := fun (q23 : ¬Tropic.Good q7 true false q11) => Iff.mp (Tropic.Op.ltNot q7 q2 q10) (@And.right _ _ (@pos q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q2)
                                                                  (@Tropic.Step.sign_cover q7 q11 q23))
                                                                have q26 := Tropic.Lin.ofGood q7 q14 true q9 false q11 (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q7 q14 5 q11 23 rfl rfl) (Classical.byContradiction q25)
                                                                have q27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q22) (Tropic.Pack.spot (Nat.pow 23 5)) q26
                                                                have q28 := @Iff.mp _ (Tropic.Good q7 true true q12) (Tropic.Op.leSub q7 q3 q2) (@And.right _ _ (@range q2))
                                                                have q29 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q14 7 q12 23 rfl rfl) q28
                                                                have q30 := @Iff.mp _ (Tropic.Good q7 true true q13) (@Tropic.Op.leSub q7 q5 _) b
                                                                have q31 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q14 10 q13 23 rfl rfl) q30
                                                                have q32 := Tropic.Lin.plus q7 q14 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q31
                                                                have q37 := fun (q1 : ¬q5 ≤ 1) => have q35 := (fun (q33 : Tropic.Good q7 true true q9) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q5 q8) q33) :);
                                                                  (Tropic.Lin.finish q7 q14 true q9 true (Tropic.Pack.spot (Nat.pow 23 0)) (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot
                                                                     (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
                                                                     (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) (Tropic.Pack.spot (Nat.pow 23 5)))
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q32) 0
                                                                     (@Tropic.checked q7 q14 _ 23 rfl rfl) q35 :)
                                                                exact Classical.byContradiction q37)))
  exact sub_le_sub_right (chop_short (step h)).1 _

variable (G : Scale) [Deep G]

set_option maxHeartbeats 4000000 in
def soft : Curve G where
  run x := chop (run (K*x))
  mono := by intro x y h; exact (chop_short (slide (by gcongr; (set_option backward.isDefEq.respectTransparency false in
                                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                let q5 := Q 507000000
                                                                have q7 := fun (q2 : ¬Tropic.Good q4 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                                  (@Q_large _)) (Tropic.Step.sign_cover _ _ q2)
                                                                have q8 := fun (q1 : ¬0 ≤ K) => q1 (Classical.byContradiction q7)
                                                                exact Classical.byContradiction q8))).1).1
  mod := by intros; (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2 _
                     let q2 := fixed ℝ
                     let q3 := chop (run (K * qi2))
                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q6 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                     let q7 := |q3|
                     let q8 := Tropic.Op.neg q6 q3
                     let q9 := Tropic.Step.zero q6
                     let q10 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))
                     have q11 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q12 := Tropic.X.NF.sub _ q9 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) _ _ (Tropic.Op.negRow q6 q3) (@Eq.refl (NSA.Obj.El q2) q9) (Tropic.X.NF.atom q6 q3) q11
                     have q13 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     let q14 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))
                     let q15 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q14
                     have q16 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q15
                     have q17 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q13 q16
                     have q18 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q8) (Tropic.X.NF.atom q6 q7) q12 q17
                     let q20 : (Hy ℝ) := hintCast (hnatCast (QN 507100000))
                     let q21 : (Hy ℝ) := hnatCast (QN 507100000)
                     have q22 := Tropic.Op.aliasEq q6 q20 q21 (Cash.NSARules.int_nat (QN 507100000))
                     let q23 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))
                     have q24 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q23
                     have q25 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 (@Eq.refl Bool true)
                     let q26 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q23
                     have q27 := Tropic.X.NF.scale q6 q21 q20 q26 q26 0 1 0 0 (@Eq.refl Bool true) q22 (Tropic.X.NF.atom q6 q21) q25
                     have q28 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q29 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q15
                     let q30 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q23
                     have q31 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q15 q30 q26 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) q15 q28 q29
                     have q32 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q20) (Tropic.X.NF.atom q6 q7) q27 q31
                     let q34 := Tropic.Step.two q6
                     let q35 := Tropic.Op.sub q6 q7 q20
                     have q36 := @Nat.le_of_ble_eq_true (Nat.succ 507100000) 510000000 rfl
                     let q37 := Q 507100000
                     let q38 := Q 510000000
                     let q39 := Tropic.Step.one q6
                     have q40 := @Iff.mp _ (¬Tropic.Cmp q6 q37 q38 q39) (@Iff.refl _) (Q_gap q36)
                     have q41 := Tropic.Step.cmp_link q6 (Scale.v G) q38 q39 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q40)
                     let q42 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q39) (Tropic.fork q6 1 (fun h => q38) fun h => q3)) (Tropic.fork q6 3 (fun h => Tropic.Step.cost q6 q37) (Tropic.fork q6 4
                       (fun h => q37) fun h => q35)) }
                     have q43 := @Iff.mp _ (¬Tropic.Cmp q6 q34 q38 q39) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                     have q44 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q34 q37) (Scale.v G))
                     have q45 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q42 1 q38 11 rfl rfl) _ _ (Tropic.spot_intro q6 q42 0 q39 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.rightMark _ _ _ _ q44)
                     have q46 := Tropic.checked q6 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                     have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q42 0 q39 11 rfl rfl) _ _ (Tropic.spot_intro q6 q42 1 q38 11 rfl rfl) q43 q41 _ q45 q46
                     have q48 := Tropic.Mag.joinOut _ _ _ _ q47 (@Tropic.Mag.forceOut q6 q42 _ q37 q39 _ (Tropic.spot_intro q6 q42 0 q39 11 rfl rfl) q38 _ (Tropic.spot_intro q6 q42 1 q38 11 rfl rfl) q40 q41 _ q45 q46)
                     have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q42 _ _ (@Tropic.Mag.ofOne q6 q42 _ (Tropic.spot_intro q6 q42 0 q39 11 rfl rfl))) _ (@Tropic.Mag.marked q6 q42 _ q37 _
                       (@Tropic.spot_intro q6 q42 3 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ q34 q37 (@Tropic.Mag.leftMark q6 _ _ _ q44)))
                     have q52 := fun (q50 : Tropic.Good q6 false false q37) => @Iff.mp (0 < q37) (¬Tropic.Good q6 true true q37) (Tropic.Op.ltNot q6 q9 q37) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q37 true q50)
                     have q53 := Tropic.spot_intro q6 q42 3 (Tropic.Step.cost q6 q37) 11 rfl rfl
                     have q54 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 _ _ _ q44)
                     have q55 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q42 4 q37 11 rfl rfl) _ _ q53 (Tropic.Step.cost_lb q6 q37) q52 q54
                     have q57 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q11 q16
                     have q58 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q3) (Tropic.X.NF.atom q6 q7) (Tropic.X.NF.atom q6 q3) q57
                     have q59 := Tropic.X.D.good _ true q35 false _ _ q58 (Tropic.Op.maxX q6 q3 q8)
                     have q60 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q10
                     have q61 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q60 (@Eq.refl Bool true)
                     have q62 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q14
                     have q63 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q62 (@Eq.refl Bool true)
                     let q64 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) q10
                     let q65 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩) q14
                     have q66 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q64 q65
                     have q67 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q61 q63 q66
                     have q68 := Tropic.X.D.good _ true q35 false _ _ q18 (Tropic.Op.maxY q6 q3 q8)
                     have q69 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q60 rfl
                     let q70 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩) q10
                     have q71 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q70 q65
                     have q72 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q69 q63 q71
                     have q73 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q10 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                     have q74 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q14 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                     have q75 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q64 q65 q70 q65 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) q15 q15 q73 q74 q16
                     have q76 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q59 q67) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q68 q72) q75
                     let q77 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q37 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))
                     have q78 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q79 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q26
                     let q80 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q77
                     let q81 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q77
                     have q82 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q80 q26 q81 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) q26 q78 q79
                     have q83 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q21 q37) (Tropic.X.NF.atom q6 q21) (Tropic.X.NF.atom q6 q37) q82
                     have q84 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q21 q37) (@QN_cast _))
                     have q85 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q86 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6))
                     have q87 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q80 q26 q81 q30 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) (@Cash.Proof.z
                       (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) q78 q85 q86
                     have q88 := Tropic.X.D.negate q6 true q35 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q80 q26) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q81 q30) (Tropic.X.D.good _ _ q35 _ _ _ q83 q84) q87
                     have q89 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q30
                     have q90 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q81 q30 q80 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) q30 q78 q89
                     have q92 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q94 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q15 q30
                     have q106 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     let q107 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q14
                     have q108 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q15 q30 q107 q26 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) (@Cash.Proof.z
                       (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) q106 q28 q86
                     let q110 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q10
                     have q111 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q110
                     have q112 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q106 q111
                     have q113 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q110 q26
                     have q114 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q112 q113
                     have q120 := Tropic.X.D.good _ false q3 true _ _ q83 (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q21 q37) (@QN_cast _))
                     have q122 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q85 q111
                     have q127 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q11 q106 q86
                     have q128 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q129 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q110 q107 q15 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) q110 q128 q111
                     have q130 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q110 q30
                     have q131 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q15 q30 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q110 q107) q110 (@Cash.Proof.node (NSA.Obj.El q2)
                       (Tropic.X.NF.setup q6) q110 q30) q129 q130
                     have q134 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q92 q79
                     have q135 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q21 q37)) (Tropic.Op.eqSub q6 q21 q37) (QN_cast 507100000)
                     have q137 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q28 q111
                     have q140 := fun (q1 : ¬Scale.Mod G q3) => have q105 := (fun (q33 : Tropic.Cmp q6 q34 q3 q35) => have q98 := (fun (q56 : ¬Tropic.Cmp q6 q34 q35 q37) => have q91 := (Tropic.X.D.small q6 true q35 true q37 q81
                       (Tropic.X.NF.atom q6 q37) q56 :); have q93 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate q6 true q35 q81 q80 q91 q92) q88 q90 :); have q95 := (Tropic.X.D.plus q6 true q35 q15 q30 (@Cash.Proof.node (NSA.Obj.El q2)
                       (Tropic.X.NF.setup q6) q15 q30) q76 q93 q94 :); have q96 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q95 q32) (@Iff.mp _ _ (@Tropic.Op.leSub q6 q7 q20) (@chop_bound _)) :);
                       (Tropic.Step.cmp_link _ _ _ _ q33 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q39 q1) q96 :) :); have q99 := (Tropic.Step.cmp_link _ _ _ _ q33 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q39 q1) :);
                       have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q42 5 q35 11 rfl rfl) _ _ (Tropic.spot_intro q6 q42 4 q37 11 rfl rfl) (Classical.byContradiction q98) q99 q54 :); have q101 := (Tropic.Mag.plus _ _ _ _
                       (@Tropic.Mag.weak q6 q42 _ q34 q3 _ (Tropic.spot_intro q6 q42 2 q3 11 rfl rfl) q35 _ (@Tropic.spot_intro q6 q42 5 q35 11 rfl rfl) q33 (@Tropic.Step.cmp_z q6 _ q3 q39 q1) q54) _ q100 :);
                       have q102 := (Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.plus _ _ _ _ q55 _ q101) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q42 0 q39 11 rfl rfl) _ _
                       (Tropic.spot_intro q6 q42 2 q3 11 rfl rfl) q1 q41 _ q102 (@Tropic.checked q6 q42 _ 11 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q103) :) :);
                       have q109 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q32 q105) q108 :); have q118 := (fun (q115 : Tropic.Cmp q6 q34 q3 q37) => have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (Tropic.spot_intro q6 q42 0 q39 11 rfl rfl) _ _ (Tropic.spot_intro q6 q42 2 q3 11 rfl rfl) q1 q41 _ (@Tropic.Mag.plus q6 q42 _ _ q49 _ (@Tropic.Mag.plus q6 q42 _ _ q55 _ (@Tropic.Mag.weak q6 q42 _ q34 q3 _
                       (Tropic.spot_intro q6 q42 2 q3 11 rfl rfl) q37 _ (Tropic.spot_intro q6 q42 4 q37 11 rfl rfl) q115 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q39 q1) q54))) (@Tropic.checked q6 q42 _ 11 rfl (@Eq.refl Bool true)) :);
                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q116) :) :); have q119 := (Tropic.X.D.small q6 false q3 true q37 q81 (Tropic.X.NF.atom q6 q37) q118 :); have q121 := (Tropic.X.D.plus _ _ _ _ _ _
                       (Tropic.X.D.negate _ _ _ _ _ q119 q92) (Tropic.X.D.negate _ _ _ _ _ q120 q87) q90 :); have q125 := (fun (q4 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q7 q3)) =>
                       have q19 := (Tropic.X.D.good _ false q3 false _ _ q18 (Tropic.Op.maxComp q6 q3 q8 q4) :); have q123 := (Tropic.X.D.plus q6 false q3 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q110 q26) q30 q110
                       (Tropic.X.D.plus _ _ _ _ _ _ q19 q109 q114) q121 q122 :); have q124 := (Tropic.X.D.donePos _ _ _ _ q123 (Tropic.X.NF.atom q6 q3) :); (Tropic.Step.cmp_z q6 (Scale.v G) q3 q39 q1 q124 :) :);
                       have q126 := (Tropic.X.D.good _ false q3 true _ _ q58 (Classical.byContradiction q125) :); have q132 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q126 q127)
                       (Tropic.X.D.small _ false _ false _ _ q32 q105) q131 :); have q133 := (Tropic.X.D.small q6 false q3 false q37 q81 (Tropic.X.NF.atom q6 q37) q118 :); have q136 := (Tropic.X.D.plus _ _ _ _ _ _ q133
                       (Tropic.X.D.good _ _ q3 _ _ _ q83 q135) q134 :); have q138 := (Tropic.X.D.plus q6 false q3 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q110 q30) q26 q110 q132 q136 q137 :);
                       have q139 := (Tropic.X.D.donePos _ _ _ _ q138 (Tropic.X.NF.atom q6 q3) :); (Tropic.Step.cmp_z q6 (Scale.v G) q3 q39 q1 q139 :)
                     exact Classical.byContradiction q140)
  legal := by exact fun I => plot_fun fun J r x a => Plot.app (legal_chop J) (Plot.app (legal_run J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
    (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty K) J) ‹Plot x›)))

def hard : Curve G where
  run x := chop (hfloor (K*x))
  mono := by
    intro x y h
    have a : K*x ≤ K*y := by gcongr; (set_option backward.isDefEq.respectTransparency false in
                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                      let q5 := Q 507000000
                                      have q7 := fun (q2 : ¬Tropic.Good q4 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                        (Tropic.Step.sign_cover _ _ q2)
                                      have q8 := fun (q1 : ¬0 ≤ K) => q1 (Classical.byContradiction q7)
                                      exact Classical.byContradiction q8)
    have b : (hfloor (K*x) : ℝˢ) ≤ hfloor (K*y) := by
      (suffices q0 : ∀ (capture : ℝ) ⦃x y : ℝ⦄, capture * x ≤ capture * y → LE.le (α := ℝ) (Int.cast ⌊capture * x⌋) (Int.cast ⌊capture * y⌋) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q9 := K * x
          let q12 := K * y
          have q17 := @hintCast._proof_1 ℝ Real.instIntCast (hfloor q9)
          have q23 := @hintCast._proof_1 ℝ Real.instIntCast (hfloor q12)
          have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (Q 507000000) q2) => have q36 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 x q4) =>
            have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul K x) _ (@Transfer.Prog.models_push q1 _ _ _ _ x _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
            (@Transfer.Prog.models_empty q1) q3) q5) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q9 _ (fun i => q2 i * q4 i) (@Transfer.Prog.models_empty q1) q8 :); have q34 := (fun (q6 : ShelfModel.Sample → ℝ)
            (q7 : Rep q1 y q6) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul K y) _ (@Transfer.Prog.models_push q1 _ _ _ _ y _ q6 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
            (@Transfer.Prog.models_empty q1) q3) q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q12 _ (fun i => q2 i * q6 i) q10 q11 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :);
            have q33 := (fun (q15 : Reidx q1) (q16 : ∀ (i : ShelfModel.Sample), q2 (q15.run i) * q4 (q15.run i) ≤ q2 (q15.run i) * q6 (q15.run i)) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul K x) _
            (@Transfer.Prog.models_push _ _ _ _ _ x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx q1 _ _ _ q2 q3 q15)) (@Rep.reidx q1 _ _ x q4 q5 q15)) :);
            have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q9 _ (fun i => q2 (q15.run i) * q4 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
            (hfloor._proof_1 q9) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hfloor q9) _ (fun i => ⌊q2 (q15.run i) * q4 (q15.run i)⌋) (@Transfer.Prog.models_empty q15.stage) q20 :);
            have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hfloor q9)) _ (fun i => Int.cast ⌊q2 (q15.run i) * q4 (q15.run i)⌋) (@Transfer.Prog.models_empty q15.stage)
            (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q21) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul K y) _ (@Transfer.Prog.models_push _ _ _ _ _ y _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx q1 _ _ _ q2 q3 q15)) (@Rep.reidx q1 _ _ y q6 q7 q15)) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q12 _ (fun i => q2
            (q15.run i) * q6 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 q12) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
            (hfloor q12) _ (fun i => ⌊q2 (q15.run i) * q6 (q15.run i)⌋) (@Transfer.Prog.models_empty q15.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hfloor q12)) _ (fun i => Int.cast ⌊q2
            (q15.run i) * q6 (q15.run i)⌋) q22 (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q27) :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q28 :); have q31 := (fun (q30 : ShelfModel.Sample) => @q0 _ _ _
            (q16 q30) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q29 q31) :) :); (Transfer.dischargeProof _ _ _ a _ q14 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q34 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q38 :)
          exact Transfer.doneClose _ _ q40); clear x y h a; intro capture x y a); exact_mod_cast Int.floor_mono a
    exact (chop_short b).1
  mod := by intros; (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2 _
                     let q2 := fixed ℝ
                     let q3 := chop (hintCast (hfloor (K * qi2)))
                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q6 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                     let q7 := |q3|
                     let q8 := Tropic.Op.neg q6 q3
                     let q9 := Tropic.Step.zero q6
                     let q10 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))
                     have q11 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q12 := Tropic.X.NF.sub _ q9 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) _ _ (Tropic.Op.negRow q6 q3) (@Eq.refl (NSA.Obj.El q2) q9) (Tropic.X.NF.atom q6 q3) q11
                     have q13 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     let q14 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))
                     let q15 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q14
                     have q16 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q15
                     have q17 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q13 q16
                     have q18 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q8) (Tropic.X.NF.atom q6 q7) q12 q17
                     let q20 : (Hy ℝ) := hintCast (hnatCast (QN 507100000))
                     let q21 : (Hy ℝ) := hnatCast (QN 507100000)
                     have q22 := Tropic.Op.aliasEq q6 q20 q21 (Cash.NSARules.int_nat (QN 507100000))
                     let q23 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))
                     have q24 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q23
                     have q25 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 (@Eq.refl Bool true)
                     let q26 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q23
                     have q27 := Tropic.X.NF.scale q6 q21 q20 q26 q26 0 1 0 0 (@Eq.refl Bool true) q22 (Tropic.X.NF.atom q6 q21) q25
                     have q28 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q29 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q15
                     let q30 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q23
                     have q31 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q15 q30 q26 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) q15 q28 q29
                     have q32 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q20) (Tropic.X.NF.atom q6 q7) q27 q31
                     let q34 := Tropic.Step.two q6
                     let q35 := Tropic.Op.sub q6 q7 q20
                     have q36 := @Nat.le_of_ble_eq_true (Nat.succ 507100000) 510000000 rfl
                     let q37 := Q 507100000
                     let q38 := Q 510000000
                     let q39 := Tropic.Step.one q6
                     have q40 := @Iff.mp _ (¬Tropic.Cmp q6 q37 q38 q39) (@Iff.refl _) (Q_gap q36)
                     have q41 := Tropic.Step.cmp_link q6 (Scale.v G) q38 q39 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q40)
                     let q42 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q39) (Tropic.fork q6 1 (fun h => q38) fun h => q3)) (Tropic.fork q6 3 (fun h => Tropic.Step.cost q6 q37) (Tropic.fork q6 4
                       (fun h => q37) fun h => q35)) }
                     have q43 := @Iff.mp _ (¬Tropic.Cmp q6 q34 q38 q39) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                     have q44 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q34 q37) (Scale.v G))
                     have q45 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q42 1 q38 11 rfl rfl) _ _ (Tropic.spot_intro q6 q42 0 q39 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.rightMark _ _ _ _ q44)
                     have q46 := Tropic.checked q6 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                     have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q42 0 q39 11 rfl rfl) _ _ (Tropic.spot_intro q6 q42 1 q38 11 rfl rfl) q43 q41 _ q45 q46
                     have q48 := Tropic.Mag.joinOut _ _ _ _ q47 (@Tropic.Mag.forceOut q6 q42 _ q37 q39 _ (Tropic.spot_intro q6 q42 0 q39 11 rfl rfl) q38 _ (Tropic.spot_intro q6 q42 1 q38 11 rfl rfl) q40 q41 _ q45 q46)
                     have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q42 _ _ (@Tropic.Mag.ofOne q6 q42 _ (Tropic.spot_intro q6 q42 0 q39 11 rfl rfl))) _ (@Tropic.Mag.marked q6 q42 _ q37 _
                       (@Tropic.spot_intro q6 q42 3 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ q34 q37 (@Tropic.Mag.leftMark q6 _ _ _ q44)))
                     have q52 := fun (q50 : Tropic.Good q6 false false q37) => @Iff.mp (0 < q37) (¬Tropic.Good q6 true true q37) (Tropic.Op.ltNot q6 q9 q37) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q37 true q50)
                     have q53 := Tropic.spot_intro q6 q42 3 (Tropic.Step.cost q6 q37) 11 rfl rfl
                     have q54 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 _ _ _ q44)
                     have q55 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q42 4 q37 11 rfl rfl) _ _ q53 (Tropic.Step.cost_lb q6 q37) q52 q54
                     have q57 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q11 q16
                     have q58 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q3) (Tropic.X.NF.atom q6 q7) (Tropic.X.NF.atom q6 q3) q57
                     have q59 := Tropic.X.D.good _ true q35 false _ _ q58 (Tropic.Op.maxX q6 q3 q8)
                     have q60 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q10
                     have q61 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q60 (@Eq.refl Bool true)
                     have q62 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q14
                     have q63 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q62 (@Eq.refl Bool true)
                     let q64 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 1⟩) q10
                     let q65 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩) q14
                     have q66 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q64 q65
                     have q67 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q61 q63 q66
                     have q68 := Tropic.X.D.good _ true q35 false _ _ q18 (Tropic.Op.maxY q6 q3 q8)
                     have q69 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q60 rfl
                     let q70 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 1⟩) q10
                     have q71 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q70 q65
                     have q72 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q69 q63 q71
                     have q73 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q10 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                     have q74 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q14 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                     have q75 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q64 q65 q70 q65 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) q15 q15 q73 q74 q16
                     have q76 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q59 q67) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q68 q72) q75
                     let q77 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q37 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q6))
                     have q78 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q79 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q26
                     let q80 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q77
                     let q81 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q77
                     have q82 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q80 q26 q81 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) q26 q78 q79
                     have q83 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q21 q37) (Tropic.X.NF.atom q6 q21) (Tropic.X.NF.atom q6 q37) q82
                     have q84 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q21 q37) (@QN_cast _))
                     have q85 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q86 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6))
                     have q87 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q80 q26 q81 q30 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) (@Cash.Proof.z
                       (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) q78 q85 q86
                     have q88 := Tropic.X.D.negate q6 true q35 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q80 q26) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q81 q30) (Tropic.X.D.good _ _ q35 _ _ _ q83 q84) q87
                     have q89 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q30
                     have q90 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q81 q30 q80 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) q30 q78 q89
                     have q92 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q94 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q15 q30
                     have q106 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     let q107 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q14
                     have q108 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q15 q30 q107 q26 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) (@Cash.Proof.z
                       (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) q106 q28 q86
                     let q110 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q10
                     have q111 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q110
                     have q112 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q106 q111
                     have q113 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q110 q26
                     have q114 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q112 q113
                     have q120 := Tropic.X.D.good _ false q3 true _ _ q83 (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q21 q37) (@QN_cast _))
                     have q122 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q85 q111
                     have q127 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q11 q106 q86
                     have q128 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q129 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q110 q107 q15 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q6)) q110 q128 q111
                     have q130 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q110 q30
                     have q131 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q15 q30 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q110 q107) q110 (@Cash.Proof.node (NSA.Obj.El q2)
                       (Tropic.X.NF.setup q6) q110 q30) q129 q130
                     have q134 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q92 q79
                     have q135 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q21 q37)) (Tropic.Op.eqSub q6 q21 q37) (QN_cast 507100000)
                     have q137 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q28 q111
                     have q140 := fun (q1 : ¬Scale.Mod G q3) => have q105 := (fun (q33 : Tropic.Cmp q6 q34 q3 q35) => have q98 := (fun (q56 : ¬Tropic.Cmp q6 q34 q35 q37) => have q91 := (Tropic.X.D.small q6 true q35 true q37 q81
                       (Tropic.X.NF.atom q6 q37) q56 :); have q93 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate q6 true q35 q81 q80 q91 q92) q88 q90 :); have q95 := (Tropic.X.D.plus q6 true q35 q15 q30 (@Cash.Proof.node (NSA.Obj.El q2)
                       (Tropic.X.NF.setup q6) q15 q30) q76 q93 q94 :); have q96 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q95 q32) (@Iff.mp _ _ (@Tropic.Op.leSub q6 q7 q20) (@chop_bound _)) :);
                       (Tropic.Step.cmp_link _ _ _ _ q33 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q39 q1) q96 :) :); have q99 := (Tropic.Step.cmp_link _ _ _ _ q33 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q39 q1) :);
                       have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q42 5 q35 11 rfl rfl) _ _ (Tropic.spot_intro q6 q42 4 q37 11 rfl rfl) (Classical.byContradiction q98) q99 q54 :); have q101 := (Tropic.Mag.plus _ _ _ _
                       (@Tropic.Mag.weak q6 q42 _ q34 q3 _ (Tropic.spot_intro q6 q42 2 q3 11 rfl rfl) q35 _ (@Tropic.spot_intro q6 q42 5 q35 11 rfl rfl) q33 (@Tropic.Step.cmp_z q6 _ q3 q39 q1) q54) _ q100 :);
                       have q102 := (Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.plus _ _ _ _ q55 _ q101) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q42 0 q39 11 rfl rfl) _ _
                       (Tropic.spot_intro q6 q42 2 q3 11 rfl rfl) q1 q41 _ q102 (@Tropic.checked q6 q42 _ 11 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q103) :) :);
                       have q109 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q32 q105) q108 :); have q118 := (fun (q115 : Tropic.Cmp q6 q34 q3 q37) => have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (Tropic.spot_intro q6 q42 0 q39 11 rfl rfl) _ _ (Tropic.spot_intro q6 q42 2 q3 11 rfl rfl) q1 q41 _ (@Tropic.Mag.plus q6 q42 _ _ q49 _ (@Tropic.Mag.plus q6 q42 _ _ q55 _ (@Tropic.Mag.weak q6 q42 _ q34 q3 _
                       (Tropic.spot_intro q6 q42 2 q3 11 rfl rfl) q37 _ (Tropic.spot_intro q6 q42 4 q37 11 rfl rfl) q115 (Tropic.Step.cmp_z q6 (Scale.v G) q3 q39 q1) q54))) (@Tropic.checked q6 q42 _ 11 rfl (@Eq.refl Bool true)) :);
                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q116) :) :); have q119 := (Tropic.X.D.small q6 false q3 true q37 q81 (Tropic.X.NF.atom q6 q37) q118 :); have q121 := (Tropic.X.D.plus _ _ _ _ _ _
                       (Tropic.X.D.negate _ _ _ _ _ q119 q92) (Tropic.X.D.negate _ _ _ _ _ q120 q87) q90 :); have q125 := (fun (q4 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q7 q3)) =>
                       have q19 := (Tropic.X.D.good _ false q3 false _ _ q18 (Tropic.Op.maxComp q6 q3 q8 q4) :); have q123 := (Tropic.X.D.plus q6 false q3 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q110 q26) q30 q110
                       (Tropic.X.D.plus _ _ _ _ _ _ q19 q109 q114) q121 q122 :); have q124 := (Tropic.X.D.donePos _ _ _ _ q123 (Tropic.X.NF.atom q6 q3) :); (Tropic.Step.cmp_z q6 (Scale.v G) q3 q39 q1 q124 :) :);
                       have q126 := (Tropic.X.D.good _ false q3 true _ _ q58 (Classical.byContradiction q125) :); have q132 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q126 q127)
                       (Tropic.X.D.small _ false _ false _ _ q32 q105) q131 :); have q133 := (Tropic.X.D.small q6 false q3 false q37 q81 (Tropic.X.NF.atom q6 q37) q118 :); have q136 := (Tropic.X.D.plus _ _ _ _ _ _ q133
                       (Tropic.X.D.good _ _ q3 _ _ _ q83 q135) q134 :); have q138 := (Tropic.X.D.plus q6 false q3 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q6) q110 q30) q26 q110 q132 q136 q137 :);
                       have q139 := (Tropic.X.D.donePos _ _ _ _ q138 (Tropic.X.NF.atom q6 q3) :); (Tropic.Step.cmp_z q6 (Scale.v G) q3 q39 q1 q139 :)
                     exact Classical.byContradiction q140)
  legal := by exact fun I => plot_fun fun J r x a => Plot.app (legal_chop J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J)
    (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌊ρ.2⌋) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ)
    (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty K) J) ‹Plot x›))))))

open Classical in
def pose (s : Bit) (f : Curve G) :=
  if s = plus then f else f.flip

omit [Deep G] in
theorem legal_pose : Legal (pose G) := by unfold pose; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_1) (legal_auto Bit J_1)) (Plot.app
                                            (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto plus J_1)) ‹Plot x_1› (Plot.app (Curve.legal_flip J_1) ‹Plot x_1›)

abbrev wind (s) := pose G s (soft G)
abbrev dial (s) := pose G s (hard G)
theorem legal_dial : Legal (dial G) := by unfold dial; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_pose G J) ‹Plot x›) (legal_auto (hard G) J)

theorem wind_flip (s) : (wind G s).flip = wind G (rev s) := by
  rcases signs s with rfl|rfl <;> simp [wind,pose]
  unfold Curve.flip; congr; funext; simp [soft]

set_option maxHeartbeats 4000000 in
theorem gentle : (soft G).Gentle (pearl G) (skips*K) := by
  constructor
  · intro x y h
    have d := slide (show K*x ≤ K*y by gcongr; (set_option backward.isDefEq.respectTransparency false in
                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                let q5 := Q 507000000
                                                have q7 := fun (q2 : ¬Tropic.Good q4 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                                  (Tropic.Step.sign_cover _ _ q2)
                                                have q8 := fun (q1 : ¬0 ≤ K) => q1 (Classical.byContradiction q7)
                                                exact Classical.byContradiction q8))
    simpa [soft, mul_assoc,mul_sub] using (chop_short d.1).2.trans d.2
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 : (Hy ℝ) := hnatCast skips
     let q3 := q2 * K
     let q4 := Q 509100000
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.one q7
     have q9 := @Nat.le_of_ble_eq_true (Nat.succ 509100000) 510000000 rfl
     have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q4 (Q 510000000) q8) (@Iff.refl _) (Q_gap q9)
     have q11 := Tropic.Step.cmp_link q7 (Scale.v G) (Q 510000000) q8 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10)
     let q12 := Scale.R.val (Scale.res G q4)
     let q13 := q4 - q12
     let q14 := Q 507000000
     let q15 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q13) (Tropic.fork q7 1 (fun h => q8) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => Q 510000000) fun h =>
                                        Tropic.Step.cost q7 q4) (Tropic.fork q7 5 (fun h => q12) fun h => Tropic.Step.cost q7 q12))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h => q3) (Tropic.fork q7 8 (fun h => q2) fun h => q14))
       (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q14) fun h => Tropic.Step.cost q7 (Q 509050000)) (Tropic.fork q7 12 (fun h => Q 509050000) fun h => Tropic.Op.sub q7 q2 (Q 509050000)))) }
     have q16 := Tropic.spot_intro q7 q15 3 (Q 510000000) 15 rfl rfl
     have q17 := Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q7 q15 1 q8 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q7 _ q4 _ (@Tropic.Mag.rootMark q7 _))
     have q18 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 3))))) 15 rfl rfl
     have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q8 15 rfl rfl) _ _ q16 q10 q11 _ q17 q18
     have q20 := @Nat.le_of_ble_eq_true (Nat.succ 509050000) 509100000 rfl
     have q21 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509050000) q4 q8) (@Iff.refl _) (Q_gap q20)
     let q22 := Tropic.Step.two q7
     have q23 := Tropic.spot_intro q7 q15 4 (Tropic.Step.cost q7 q4) 15 rfl rfl
     have q24 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q4 (Scale.v G))
     have q25 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q7 q15 2 q4 15 rfl rfl) _ _ q23 (Tropic.Step.cost_lb q7 q4) (Tropic.Step.cmp_z _ _ _ _ q21) q24
     have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q15 _ q4 _ (@Tropic.spot_intro q7 q15 4 _ 15 rfl rfl) (@Tropic.Mag.leftMark q7 _ q4 _ (@Tropic.Mag.rootMark q7 _))) _ q25
     have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q15 _ _ (@Tropic.Mag.ofOne q7 q15 _ (Tropic.spot_intro q7 q15 1 q8 15 rfl rfl))) _ q26
     have q30 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q4 q8) => have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q15 2 q4 15 rfl rfl) q5 q11 _ q27
       (@Tropic.checked q7 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q28) :)
     have q31 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q30)
     have q32 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q13) (@Iff.refl _) q31
     have q35 := Tropic.spot_intro q7 q15 6 (Tropic.Step.cost q7 q12) 15 rfl rfl
     have q36 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 509050000) q12) q14)
     have q37 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q36)
     have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q15 _ _ (@Tropic.Mag.ofOne q7 q15 _ (Tropic.spot_intro q7 q15 1 q8 15 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q35 q37)
     have q40 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 509050000) q12) q14)
     have q49 := fun (q47 : Tropic.Good q7 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q7 true true q14) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q14) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q14 true q47)
     have q50 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q7 q15 9 q14 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 10 _ 15 rfl rfl) (Tropic.Step.cost_lb q7 q14) q49 q40
     have q51 := Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.marked q7 q15 _ _ _ (@Tropic.spot_intro q7 q15 11 _ 15 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ q12 (Tropic.Mag.leftMark _ _ _ _ q36)))
     have q52 := Tropic.spot_intro q7 q15 12 (Q 509050000) 15 rfl rfl
     have q53 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509050000 rfl
     have q54 := @Iff.mp _ (¬Tropic.Cmp q7 q14 (Q 509050000) q8) (@Iff.refl _) (Q_gap q53)
     have q55 := Tropic.Mag.weak _ _ _ q22 _ _ q52 _ _ (@Tropic.spot_intro q7 q15 11 _ 15 rfl rfl) (Tropic.Step.cost_lb q7 (Q 509050000)) (Tropic.Step.cmp_z _ _ _ _ q54) q40
     have q57 := Tropic.spot_intro q7 q15 13 (Tropic.Op.sub q7 q2 (Q 509050000)) 15 rfl rfl
     have q58 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q2 _) (@QN_cast _))
     have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q15 _ _ (@Tropic.Mag.ofOne q7 q15 _ (Tropic.spot_intro q7 q15 1 q8 15 rfl rfl))) _ (@Tropic.Mag.plus q7 q15 _ _ (@Tropic.Mag.marked q7 q15 _ _ _
       (@Tropic.spot_intro q7 q15 11 _ 15 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ q12 (Tropic.Mag.leftMark _ _ _ _ q36))) _ q55)
     have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q8 15 rfl rfl) _ _ q52 q54 q11 _ q73 (@Tropic.checked q7 q15 _ 15 rfl rfl)
     have q85 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q15 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q15 2 q4 15 rfl rfl) q21 q11
     have q87 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
     have q89 := fun (q1 : ¬Grow (Scale.R.val (pearl G)) q3 1) => have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q15 _ _ (@Tropic.Mag.ofMul q7 q15 q2 _ (@Tropic.spot_intro q7 q15 8 q2 15 rfl rfl) q14 _
       (@Tropic.spot_intro q7 q15 9 q14 15 rfl rfl) q3 _ (Tropic.spot_intro q7 q15 7 q3 15 rfl rfl) rfl (@Tropic.Step.cmp_z q7 q12 q3 q8 q1))) _ (@Tropic.Mag.marked q7 q15 _ q14 _ (@Tropic.spot_intro q7 q15 10 _ 15 rfl rfl)
       (@Tropic.Mag.rightMark q7 _ _ q14 q36)) :); have q46 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q15 _ _ (@Tropic.Mag.ofOne q7 q15 _ (Tropic.spot_intro q7 q15 1 q8 15 rfl rfl))) _ q45 :); have q64 := (fun
       (q61 : Tropic.Good q7 true true q2) => have q62 := (Tropic.Step.sign_zero q7 q2 (trop_hnatCast (QN 509050000)) q61 :); (Tropic.Step.cmp_z q7 q12 q3 q8 q1 (Tropic.Step.prod_left q7 q2 q14 q3 rfl q62) :) :); have q66 := (fun
       (q56 : ¬Tropic.Cmp q7 q22 q2 (Q 509050000)) => have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q52 q56) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 13))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q57 q58) :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q15 _ q2 _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 13 _ 15 rfl rfl) _ _ q52 q2 _
       (Tropic.spot_intro q7 q15 8 q2 15 rfl rfl) (@Tropic.Op.subRow q7 q2 _))) _ q59 :); (Tropic.Lin.finish q7 q15 true q2 true (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q7 q15 8 q2 15 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) q60 0 (@Tropic.checked q7 q15 _ 15 rfl rfl) q64 :) :); have q69 := (fun (q67 : Tropic.Good q7 false false q2) => Tropic.Step.cmp_z q7 q12 q3 q8 q1
       (Tropic.Step.prod_left q7 q2 q14 q3 rfl q67) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 8 q2 15 rfl rfl) _ _ q52 (Classical.byContradiction q66) q69 q40 :); have q71 := (Tropic.Mag.plus _ _ _ _ q51 _
       (Tropic.Mag.plus _ _ _ _ q55 _ q70) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q15 7 q3 15 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q46 _ q71)
       (@Tropic.checked q7 q15 _ 15 rfl rfl) :); have q76 := (fun (q34 : Tropic.Promo q7 true q4 q12) => have q39 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q34) (Tropic.Step.cmp_z _ _ _ _ q21) :);
       have q41 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q7 q15 5 q12 15 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q7 q12) q39 q40 :); have q42 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q7 q15 2 q4 15 rfl rfl) _ _
       (Tropic.spot_intro q7 q15 5 q12 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q34) (Tropic.Step.cmp_z _ _ _ _ q21) q40 :); have q43 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q41 _ q42) :);
       have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q15 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q15 2 q4 15 rfl rfl) q21 q11 _ q43 (@Tropic.checked q7 q15 _ 15 rfl rfl) :); have q75 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q44 q72) q74 :); (Tropic.Mag.finish _ _ q75 :) :); have q77 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q15 5 q12 15 rfl rfl) q76 :); have q82 := (fun
       (q33 : ¬Tropic.Promo q7 true q4 q13) => have q78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q13 15 rfl rfl) q33 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q77
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q15 _ q4 _ (@Tropic.Lin.radd q7 q15 q13 _ (@Tropic.spot_intro q7 q15 0 q13 15 rfl rfl) q12 _
       (@Tropic.spot_intro q7 q15 5 q12 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q15 2 q4 15 rfl rfl) (@Tropic.Op.subRow q7 q4 q12))) _ q79 :); (Tropic.Lin.finish q7 q15 true q4 true (Tropic.Pack.spot (Nat.pow 15 2))
       (Tropic.spot_intro q7 q15 2 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q80 0 (@Tropic.checked q7 q15 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q4) (@And.left _ _
       (@Q_large _))) :) :); have q83 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q82) :); have q84 := (Tropic.Step.cmp_link _ q22 _ _ q83 (Tropic.Step.cmp_z _ _ _ _ q21) :); have q86 := (Tropic.Mag.weak _ _ _ q22 _ _
       (Tropic.spot_intro q7 q15 2 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q15 0 q13 15 rfl rfl) q83 (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q15 0 q13 15 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q8 15 rfl rfl) q32 q84 _ (Tropic.Mag.plus _ _ _ _ q85 _ q86) q87 :); (Tropic.Mag.finish _ _ q88 :)
     exact Classical.byContradiction q89)
  · unfold soft; dsimp; (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         let q2 := chop (run (K * 0))
                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                         let q6 := |q2|
                         let q7 := Tropic.Op.neg q5 q2
                         let q8 := Tropic.Step.zero q5
                         let q9 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                         have q10 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q11 := Tropic.X.NF.sub _ q8 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.negRow q5 q2) (@Eq.refl (Hy ℝ) q8) (Tropic.X.NF.atom q5 q2) q10
                         have q12 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         let q13 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                         let q14 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q13
                         have q15 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q14
                         have q16 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q12 q15
                         have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q6 q7) (Tropic.X.NF.atom q5 q6) q11 q16
                         let q19 : (Hy ℝ) := hintCast (hnatCast (QN 507100000))
                         let q20 : (Hy ℝ) := hnatCast (QN 507100000)
                         have q21 := Tropic.Op.aliasEq q5 q19 q20 (Cash.NSARules.int_nat (QN 507100000))
                         let q22 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                         have q23 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q22
                         have q24 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 (@Eq.refl Bool true)
                         let q25 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q22
                         have q26 := Tropic.X.NF.scale q5 q20 q19 q25 q25 0 1 0 0 (@Eq.refl Bool true) q21 (Tropic.X.NF.atom q5 q20) q24
                         have q27 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q28 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q22
                         have q29 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q5) q14 q28 q25 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q14 q27 q15
                         have q30 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q6 q19) (Tropic.X.NF.atom q5 q6) q26 q29
                         let q32 := Tropic.Step.two q5
                         let q33 := Tropic.Op.sub q5 q6 q19
                         have q34 := @Nat.le_of_ble_eq_true (Nat.succ 509100000) 510000000 rfl
                         let q35 := Q 509100000
                         let q36 := Q 510000000
                         let q37 := Tropic.Step.one q5
                         have q38 := @Iff.mp _ (¬Tropic.Cmp q5 q35 q36 q37) (@Iff.refl _) (Q_gap q34)
                         have q39 := Tropic.Step.cmp_link q5 (Scale.v G) q36 q37 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q38)
                         let q40 := Q 507100000
                         let q41 := Scale.R.val (Scale.res G q35)
                         let q42 := q35 - q41
                         let q43 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q37) fun h => q40) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q40) (Tropic.fork q5 3 (fun h =>
                                                            q35) fun h => Tropic.Step.cost q5 q41))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q41) (Tropic.fork q5 6 (fun h => q2) fun h => q33)) (Tropic.fork q5 8 (fun h => q36)
                           (Tropic.fork q5 9 (fun h => q42) fun h => Tropic.Step.cost q5 q35))) }
                         have q44 := Tropic.spot_intro q5 q43 2 (Tropic.Step.cost q5 q40) 11 rfl rfl
                         have q45 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q32 q40) q41)
                         have q46 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q45)
                         have q49 := fun (q47 : Tropic.Good q5 false false q40) => @Iff.mp (0 < q40) (¬Tropic.Good q5 true true q40) (Tropic.Op.ltNot q5 q8 q40) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q40 true q47)
                         have q50 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q5 q43 1 q40 11 rfl rfl) _ _ q44 (Tropic.Step.cost_lb q5 q40) q49 (@Tropic.Mag.leftMark q5 _ q32 q40 (Tropic.Mag.leftMark _ _ _ _ q45))
                         have q51 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q44 q46) _ q50
                         have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q37 11 rfl rfl))) _ q51
                         have q53 := @Iff.mp _ (¬Tropic.Cmp q5 q32 q40 q37) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                         have q54 := Tropic.checked q5 q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                         have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q43 0 q37 11 rfl rfl) _ _ (Tropic.spot_intro q5 q43 1 q40 11 rfl rfl) q53 q39 _ q52 q54
                         have q58 := @Iff.mp _ (¬Tropic.Cmp q5 q32 q36 q37) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                         have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q43 8 q36 11 rfl rfl) _ _ (Tropic.spot_intro q5 q43 0 q37 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q38) (@Tropic.Mag.rightMark q5 _ q32 _
                           (@Tropic.Mag.rootMark q5 _))
                         have q60 := Tropic.checked q5 q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) 11 rfl rfl
                         have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q43 0 q37 11 rfl rfl) _ _ (Tropic.spot_intro q5 q43 8 q36 11 rfl rfl) q58 q39 _ q59 q60
                         have q63 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q32 q35) (Scale.v G))
                         have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q43 8 q36 11 rfl rfl) _ _ (Tropic.spot_intro q5 q43 0 q37 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.rightMark _ _ _ _ q63)
                         have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q43 0 q37 11 rfl rfl) _ _ (Tropic.spot_intro q5 q43 8 q36 11 rfl rfl) q58 q39 _ q64 q60
                         have q66 := Tropic.Mag.joinOut _ _ _ _ q65 (@Tropic.Mag.forceOut q5 q43 _ q35 q37 _ (Tropic.spot_intro q5 q43 0 q37 11 rfl rfl) q36 _ (Tropic.spot_intro q5 q43 8 q36 11 rfl rfl) q38 q39 _ q64 q60)
                         have q67 := @Nat.le_of_ble_eq_true (Nat.succ 507100000) 509100000 rfl
                         have q68 := @Iff.mp _ (¬Tropic.Cmp q5 q40 q35 q37) (@Iff.refl _) (Q_gap q67)
                         have q69 := Tropic.spot_intro q5 q43 10 (Tropic.Step.cost q5 q35) 11 rfl rfl
                         have q70 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ _ q63)
                         have q71 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q5 q43 3 q35 11 rfl rfl) _ _ q69 (Tropic.Step.cost_lb q5 q35) (Tropic.Step.cmp_z _ _ _ _ q68) q70
                         have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q43 _ q35 _ (@Tropic.spot_intro q5 q43 10 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ q32 q35 (@Tropic.Mag.leftMark q5 _ _ _ q63))) _ q71
                         have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q43 _ _ (@Tropic.Mag.ofOne q5 q43 _ (Tropic.spot_intro q5 q43 0 q37 11 rfl rfl))) _ q72
                         have q76 := fun (q62 : ¬Tropic.Cmp q5 (Scale.v G) q35 q37) => have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q43 0 q37 11 rfl rfl) _ _ (Tropic.spot_intro q5 q43 3 q35 11 rfl rfl) q62 q39 _ q73
                           (@Tropic.checked q5 q43 _ 11 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q74) :)
                         have q77 := Tropic.Op.impApp _ _ (@Scale.res_approx G q35) (Classical.byContradiction q76)
                         have q78 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q37 q42) (@Iff.refl _) q77
                         let q80 := Tropic.Mag.join q5 q32 (Scale.v G)
                         have q81 := Tropic.Mag.strong _ _ q80 _ _ _ (Tropic.spot_intro q5 q43 0 q37 11 rfl rfl) _ _ (Tropic.spot_intro q5 q43 3 q35 11 rfl rfl) q68 q39
                         have q82 := Tropic.Mag.leftMark q5 q80 q32 (Scale.v G) (Tropic.Mag.rootMark q5 q80)
                         have q86 := fun (q57 : Tropic.Promo q5 true q35 q42) => have q79 := (Tropic.Step.cmp_link _ q32 _ _ (Tropic.Step.promo_cmp _ _ _ _ q57) (Tropic.Step.cmp_z _ _ _ _ q68) :);
                           have q83 := (Tropic.Mag.weak q5 q43 q80 q32 q35 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q43 3 q35 11 rfl rfl) q42 (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.spot_intro q5 q43 9 q42 11 rfl rfl)
                           (Tropic.Step.promo_cmp _ _ _ _ q57) (Tropic.Step.cmp_z _ _ _ _ q68) q82 :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q43 9 q42 11 rfl rfl) _ _
                           (Tropic.spot_intro q5 q43 0 q37 11 rfl rfl) q78 q79 _ (Tropic.Mag.plus _ _ _ _ q81 _ q83) (@Tropic.checked q5 q43 _ 11 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q61 q84) :)
                         let q87 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q41 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                         have q88 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q89 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                         let q90 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q89
                         have q91 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q90
                         have q92 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q88 q91
                         have q93 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q35 q41) (Tropic.X.NF.atom q5 q35) (Tropic.X.NF.atom q5 q41) q92
                         have q94 := Tropic.X.D.lack q5 q35 true q42 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q90 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q87)) q93 q86
                         have q95 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q96 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                         have q97 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q95 q88 q96
                         have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q100 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q89)
                         have q101 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q88 q100
                         have q103 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q106 := fun (q56 : ¬Tropic.Promo q5 true q35 q41) => have q99 := (Tropic.X.D.lack q5 q35 true q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q87) (Tropic.X.NF.atom q5 q41) q56 :);
                           have q102 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q99 q98) (Tropic.X.D.negate _ _ _ _ _ q94 q97) q101 :); have q104 := (Tropic.X.D.doneNeg _ _ _ _ _ q102 (Tropic.X.NF.atom q5 q35) q103 :);
                           (@Iff.mp (0 < q35) (¬Tropic.Good q5 true true q35) (Tropic.Op.ltNot q5 q8 q35) (@And.left _ _ (@Q_large _)) q104 :)
                         have q107 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q106)
                         have q108 := Tropic.Step.cmp_link _ q32 _ _ q107 (Tropic.Step.cmp_z _ _ _ _ q68)
                         have q109 := Tropic.spot_intro q5 q43 4 (Tropic.Step.cost q5 q41) 11 rfl rfl
                         have q110 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q45)
                         have q111 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q5 q43 5 q41 11 rfl rfl) _ _ q109 (Tropic.Step.cost_lb q5 q41) q108 q110
                         have q112 := Tropic.Mag.plus _ _ _ _ q111 _ (@Tropic.Mag.weak q5 q43 _ q32 q35 _ (Tropic.spot_intro q5 q43 3 q35 11 rfl rfl) q41 _ (Tropic.spot_intro q5 q43 5 q41 11 rfl rfl) q107
                           (Tropic.Step.cmp_z _ _ _ _ q68) q110)
                         have q113 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q43 _ _ (@Tropic.Mag.ofUnit q5 q43 _ _ (@Tropic.Mag.ofOne q5 q43 _ (Tropic.spot_intro q5 q43 0 q37 11 rfl rfl))) _ (@Tropic.Mag.marked q5 q43 _ q41 _
                           (@Tropic.spot_intro q5 q43 4 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q41 q45))) _ q112
                         have q114 := Tropic.checked q5 q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                         have q115 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q43 0 q37 11 rfl rfl) _ _ (Tropic.spot_intro q5 q43 3 q35 11 rfl rfl) q68 q39 _ q113 q114
                         have q117 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q10 q15
                         have q118 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q6 q2) (Tropic.X.NF.atom q5 q6) (Tropic.X.NF.atom q5 q2) q117
                         have q119 := Tropic.X.D.good _ true q33 false _ _ q118 (Tropic.Op.maxX q5 q2 q7)
                         have q120 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q13
                         have q121 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q120 (@Eq.refl Bool true)
                         have q122 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q9
                         have q123 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q122 (@Eq.refl Bool true)
                         let q124 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 1⟩) q13
                         let q125 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 1⟩) q9
                         have q126 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q124 q125
                         have q127 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q121 q123 q126
                         have q128 := Tropic.X.D.good _ true q33 false _ _ q17 (Tropic.Op.maxY q5 q2 q7)
                         have q129 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q122 rfl
                         let q130 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 1⟩) q9
                         have q131 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q124 q130
                         have q132 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q121 q129 q131
                         have q133 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q13 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                         have q134 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q9 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                         have q135 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q124 q125 q124 q130 q14 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q14 q133 q134 q15
                         have q136 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q119 q127) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q128 q132) q135
                         let q137 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q40 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                         have q138 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q139 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q25
                         let q140 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q137
                         let q141 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q137
                         have q142 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q5) q140 q25 q141 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q25 q138 q139
                         have q143 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q20 q40) (Tropic.X.NF.atom q5 q20) (Tropic.X.NF.atom q5 q40) q142
                         have q144 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q20 q40) (@QN_cast _))
                         have q145 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q146 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q140 q25 q141 q28 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ)
                           (Tropic.X.NF.setup q5)) q138 q145 q96
                         have q147 := Tropic.X.D.negate q5 true q33 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q140 q25) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q141 q28) (Tropic.X.D.good _ _ q33 _ _ _ q143 q144) q146
                         have q148 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q28
                         have q149 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q5) q141 q28 q140 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q28 q138 q148
                         have q151 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q153 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q14 q28
                         have q165 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         let q166 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q13
                         have q167 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q14 q28 q166 q25 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ)
                           (Tropic.X.NF.setup q5)) q165 q27 q96
                         have q169 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q165 q139
                         let q170 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q9
                         have q171 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q25 q170
                         have q172 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q169 q171
                         have q179 := Tropic.X.D.good _ false q2 true _ _ q143 (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q20 q40) (@QN_cast _))
                         have q181 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q170
                         have q182 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q5) q25 q170 q28 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q170 q145 q181
                         have q187 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q165 q10 q96
                         have q188 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q189 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q5) q14 q28 q166 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q28 q188 q148
                         have q190 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q28 q170
                         have q191 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q5) q166 q170 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q14 q28) q28 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q28 q170) q189 q190
                         have q194 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q151 q139
                         have q195 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q20 q40)) (Tropic.Op.eqSub q5 q20 q40) (QN_cast 507100000)
                         have q197 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q27 q181
                         have q200 := fun (q1 : ¬Grow (Scale.R.val (pearl G)) q2 1) => have q164 := (fun (q31 : Tropic.Cmp q5 q32 q2 q33) => have q157 := (fun (q116 : ¬Tropic.Cmp q5 q32 q33 q40) =>
                           have q150 := (Tropic.X.D.small q5 true q33 true q40 q141 (Tropic.X.NF.atom q5 q40) q116 :); have q152 := (Tropic.X.D.negate q5 true q33 q141 q140 q150 q151 :); have q154 := (Tropic.X.D.plus q5 true q33 q14 q28
                           (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q14 q28) q136 (Tropic.X.D.plus _ _ _ _ _ _ q152 q147 q149) q153 :); have q155 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q154 q30) (@Iff.mp _ _
                           (@Tropic.Op.leSub q5 q6 q19) (@chop_bound _)) :); (Tropic.Step.cmp_link _ _ _ _ q31 (Tropic.Step.cmp_z q5 q41 q2 q37 q1) q155 :) :); have q158 := (Tropic.Step.cmp_link _ _ _ _ q31
                           (Tropic.Step.cmp_z q5 q41 q2 q37 q1) :); have q159 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q43 7 q33 11 rfl rfl) _ _ (Tropic.spot_intro q5 q43 1 q40 11 rfl rfl)
                           (Classical.byContradiction q157) q158 q110 :); have q160 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q43 _ q32 q2 _ (Tropic.spot_intro q5 q43 6 q2 11 rfl rfl) q33 _
                           (@Tropic.spot_intro q5 q43 7 q33 11 rfl rfl) q31 (@Tropic.Step.cmp_z q5 q41 q2 q37 q1) q110) _ q159 :); have q161 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q43 _ _ (@Tropic.Mag.ofUnit q5 q43 _ _
                           (@Tropic.Mag.ofOne q5 q43 _ (Tropic.spot_intro q5 q43 0 q37 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q44 q46)) _ (Tropic.Mag.plus _ _ _ _ q50 _ q160) :); have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q5 q43 0 q37 11 rfl rfl) _ _ (Tropic.spot_intro q5 q43 6 q2 11 rfl rfl) q1 q39 _ q161 (@Tropic.checked q5 q43 _ 11 rfl (@Eq.refl Bool true)) :); have q163 := (Tropic.Mag.joinOut _ _ _ _
                           (Tropic.Mag.joinOut _ _ _ _ q55 q115) q162 :); (Tropic.Mag.finish _ _ q163 :) :); have q168 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q30 q164) q167 :); have q177 := (fun
                           (q173 : Tropic.Cmp q5 q32 q2 q40) => have q174 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q43 _ _ (@Tropic.Mag.ofUnit q5 q43 _ _ (@Tropic.Mag.ofOne q5 q43 _ (Tropic.spot_intro q5 q43 0 q37 11 rfl rfl))) _
                           (Tropic.Mag.marked _ _ _ _ _ q44 q46)) _ (@Tropic.Mag.plus q5 q43 _ _ q50 _ (@Tropic.Mag.weak q5 q43 _ q32 q2 _ (Tropic.spot_intro q5 q43 6 q2 11 rfl rfl) q40 _ (Tropic.spot_intro q5 q43 1 q40 11 rfl rfl) q173
                           (Tropic.Step.cmp_z q5 q41 q2 q37 q1) q110)) :); have q175 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q43 0 q37 11 rfl rfl) _ _ (Tropic.spot_intro q5 q43 6 q2 11 rfl rfl) q1 q39 _ q174
                           (@Tropic.checked q5 q43 _ 11 rfl (@Eq.refl Bool true)) :); have q176 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q115) q175 :); (Tropic.Mag.finish _ _ q176 :) :);
                           have q178 := (Tropic.X.D.small q5 false q2 true q40 q141 (Tropic.X.NF.atom q5 q40) q177 :); have q180 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q178 q151)
                           (Tropic.X.D.negate _ _ _ _ _ q179 q146) q149 :); have q185 := (fun (q3 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q6 q2)) => have q18 := (Tropic.X.D.good _ false q2 false _ _ q17
                           (Tropic.Op.maxComp q5 q2 q7 q3) :); have q183 := (Tropic.X.D.plus q5 false q2 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q25 q170) q28 q170 (Tropic.X.D.plus _ _ _ _ _ _ q18 q168 q172) q180 q182 :);
                           have q184 := (Tropic.X.D.donePos _ _ _ _ q183 (Tropic.X.NF.atom q5 q2) :); (Tropic.Step.cmp_z q5 q41 q2 q37 q1 q184 :) :); have q186 := (Tropic.X.D.good _ false q2 true _ _ q118
                           (Classical.byContradiction q185) :); have q192 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q186 q187) (Tropic.X.D.small _ false _ false _ _ q30 q164) q191 :);
                           have q193 := (Tropic.X.D.small q5 false q2 false q40 q141 (Tropic.X.NF.atom q5 q40) q177 :); have q196 := (Tropic.X.D.plus _ _ _ _ _ _ q193 (Tropic.X.D.good _ _ q2 _ _ _ q143 q195) q194 :);
                           have q198 := (Tropic.X.D.plus q5 false q2 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q28 q170) q25 q170 q192 q196 q197 :); have q199 := (Tropic.X.D.donePos _ _ _ _ q198 (Tropic.X.NF.atom q5 q2) :);
                           (Tropic.Step.cmp_z q5 q41 q2 q37 q1 q199 :)
                         exact Classical.byContradiction q200)

theorem wind_gentle (s) : (wind G s).Gentle (pearl G) (skips*K) := by
  unfold wind pose; split; exact gentle G; exact (gentle G).flip

theorem dial_cell (s x) :
    ↑(hfloor (dial G s x)) = dial G s x ∧ |dial G s x| ≤ rawRad := by
  have t (n : ℤˢ) : (hfloor (chop n) : ℝˢ) = chop n ∧ (hfloor (-chop n) : ℝˢ) = -chop n := by
    unfold chop
    (suffices q0 : ∀ (capture : ℕ) (n : ℤ), Eq (α := ℝ) (Int.cast (Int.floor (α := ℝ) (min (Int.cast (Nat.cast capture)) (max (Int.cast n) (-Int.cast (Nat.cast capture)))))) (min (Int.cast (Nat.cast capture)) (max (Int.cast n) (-Int.cast
       (Nat.cast capture)))) ∧ Eq (α := ℝ) (Int.cast (Int.floor (α := ℝ) (-min (Int.cast (Nat.cast capture)) (max (Int.cast n) (-Int.cast (Nat.cast capture)))))) (-min (Int.cast (Nat.cast capture)) (max (Int.cast n) (-Int.cast
       (Nat.cast capture)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 : (Hy ℝ) := hintCast rawRad
        let q7 := max (hintCast n) (-q6)
        let q8 := min q6 q7
        let q9 := hfloor q8
        have q10 := @hnatCast._proof_1 ℤ instNatCastInt (QN 507100000)
        have q15 := @instMaxHy._proof_1 ℝ Real.instMax (hintCast n) (-q6)
        let q27 := -q8
        let q28 := hfloor q27
        have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 507100000) q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 507100000) _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ rawRad _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q11) :);
          have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast rawRad) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q6 _ (fun i => Int.cast (Nat.cast (q2 i)))
          (@Transfer.Prog.models_empty q1) q13 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg q6) _ q14 :); have q38 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 n q4) =>
          have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast n) _ q16 :);
          have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast n) _ (fun i => Int.cast (q4 i)) (@Transfer.Prog.models_empty q1) q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (-q6) _
          (fun i => -Int.cast (Nat.cast (q2 i))) q18 q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => max (Int.cast (q4 i)) (-Int.cast (Nat.cast (q2 i)))) q14
          (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q20) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℝ Real.instMin q6 q7) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q8 _ (fun i =>
          min (Int.cast (Nat.cast (q2 i))) (max (Int.cast (q4 i)) (-Int.cast (Nat.cast (q2 i))))) (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 q8) _ q23 :);
          have q25 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q9 _ (fun (i : ShelfModel.Sample) => Int.floor (α := ℝ) (min (Int.cast (Nat.cast (q2 i))) (max (Int.cast (q4 i)) (-Int.cast (Nat.cast (q2 i))))))
          (@Transfer.Prog.models_empty q1) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q9) _ q25 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instNegHy._proof_1 ℝ Real.instNeg q8) _ q23 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q27 _ (fun i => -min (Int.cast (Nat.cast (q2 i))) (max (Int.cast (q4 i)) (-Int.cast (Nat.cast (q2 i)))))
          (@Transfer.Prog.models_empty q1) q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 q27) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q28 _ (fun (i : ShelfModel.Sample) =>
          Int.floor (α := ℝ) (-min (Int.cast (Nat.cast (q2 i))) (max (Int.cast (q4 i)) (-Int.cast (Nat.cast (q2 i)))))) (@Transfer.Prog.models_empty q1) q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hintCast._proof_1 ℝ Real.instIntCast q28) _ q32 :); have q34 := (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ (hintCast q9) _ _ _ q26 q22) (Transfer.tr_eq _ _ (hintCast q28) _ _ _ q33 q29) :); have q36 := (fun
          (q35 : ShelfModel.Sample) => q0 (q2 q35) (q4 q35) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q34 q36) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q38 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q40 :)
        exact Transfer.doneClose _ _ q42); clear n; intro capture n)
    rw [← Int.cast_neg,← Int.cast_max,← Int.cast_min]
    simp only [← Int.cast_neg,Int.floor_intCast]; exact ⟨by simp,by simp⟩
  unfold dial pose
  split
  · exact ⟨(t _).1,chop_bound _⟩
  · rw [Curve.flip_run,abs_neg]; exact ⟨(t _).2,chop_bound _⟩
