-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Music.Audition
public import OAI.NumberTheory.RankCircuits.Flags.Hinge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

open Arena Tally
section
variable {G : Scale}

set_option maxHeartbeats 4000000 in
/-- Squared tail changes little on perturbing both points within shift brackets. -/
theorem shake_tail {A : Arena G} {U : A.Obj} {S D : G.R}
    {X Y X' Y' : U.Pt} (bx : X.box S) (by' : Y.box S)
    (ex : X.shift (-D) ≤ X' ∧ X' ≤ X.shift D)
    (ey : Y.shift (-D) ≤ Y' ∧ Y' ≤ Y.shift D)
    (d : 0 ≤ D) (s : D ≤ S)
    {a b : G.R} (al : |a| ≤ S) (eb : |a-b| ≤ D) :
    |X.tail Y a ^ 2 - X'.tail Y' b ^ 2| ≤ 40*S*D*U.mass := by
  have lo := pow_le_pow_left₀ (Pt.tail_nonneg ..) (Pt.tail_mono _ _ _ _ ex.1 ey.2
    (le_refl b)) 2
  have hi := pow_le_pow_left₀ (Pt.tail_nonneg ..) (Pt.tail_mono _ _ _ _ ex.2 ey.1
    (le_refl b)) 2
  rw [abs_sub_le_iff]
  constructor
  · refine (sub_le_sub_left lo _).trans ?_
    (suffices q0 : ∀ (x y : Scale.R G), |x| ≤ S → |y| ≤ S → max (x - y + a) 0 ^ 2 - max (x + -D - (y + D) + b) 0 ^ 2 ≤ 40 * S * D * 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Joint.rep_X G (A.Pt U) (A.lattice U) (A.add U) (A.smul U) (Obj.mass U) (Arena.Obj.const U) Pt.pair X Y (Pt.joint X Y)
        have q2 := @Joint.rep_Y G (A.Pt U) (A.lattice U) (A.add U) (A.smul U) (Obj.mass U) (Arena.Obj.const U) Pt.pair X Y (Pt.joint X Y)
        have q3 := Joint.stat_tail _ b (Joint.rep_shift _ (-D) q1) (Joint.rep_shift _ D q2)
        have q4 := @Joint.stat_mass G (A.Pt U) (A.lattice U) (A.add U) (A.smul U) (Obj.mass U) (Arena.Obj.const U) Pt.pair X Y (Pt.joint X Y)
        have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 38)
        have q10 := fun (q6 : Scale.R G) (q7 : Scale.R G) (q8 : |q6| ≤ S) (q9 : |q7| ≤ S) => q0 _ _ q8 q9
        have q11 := Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box G A U X Y _ X _ S q1) bx) (@Joint.last _ A U X Y (Pt.joint X Y) _ q10)
        have q12 := Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box G A U X Y _ Y _ S q2) by') q11
        exact Joint.stat_le _ (Joint.stat_sub _ (Joint.stat_tail _ a q1 q2) q3) (Joint.stat_mul _ (40 * S * D) q4) q12); intro _ _ _ _)
    rw [sq_sub_sq]
    clear lo hi
    rw [show 40*S*D*1 = (10*S)*(4*D) by ring]
    apply mul_le_mul <;> (first
                          | (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 qi3 qi4
                             let q2 := qi1 - qi2 + a
                             let q3 := max q2 0
                             let q4 := qi1 + -D - (qi2 + D) + b
                             let q5 := max q4 0
                             have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                             have q8 := @Scale.instIsStrictOrderedRingR G
                             let q9 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q8 }
                             let q10 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                             have q11 := @Cash.Proof.cLeaf (Scale.R G) q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 qi2) q11
                             let q13 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                             let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                             let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                             have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 qi1) q12 (@Cash.Proof.ajs (Scale.R G) q9 q14 q15)
                             let q17 := Cash.Proof.pre a 1 Cash.Proof.eps
                             let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                             let q19 := Cash.Proof.node q18 q14
                             have q20 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q9 q14 q18) (@Cash.Proof.aj (Scale.R G) q9 q15 q19)
                             have q21 := Cash.Proof.normAdd _ _ _ _ _ q16 (@Cash.Proof.normAtom (Scale.R G) q9 a) q20
                             let q22 := Cash.Proof.pre q3 1 Cash.Proof.eps
                             have q23 := @Cash.Proof.cLeaf (Scale.R G) q9 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q3) q23
                             let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                             let q26 := Cash.Proof.node q15 q25
                             have q27 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q9 q15 q25) (@Cash.Proof.aj (Scale.R G) q9 q26 q19)
                             have q29 := fun (q7 : max q2 0 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q21 q24 q27) q7
                             have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q9) q24 (@Cash.Proof.azl (Scale.R G) q9 q25)
                             have q33 := fun (q30 : max q2 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q31 q30
                             have q34 := And.right (@Cash.Rules.max_rule (Scale.R G) q9 q2 0)
                             let q37 := max q4 0
                             let q38 := Cash.Proof.pre D 1 Cash.Proof.eps
                             have q39 := @Cash.Proof.cLeaf (Scale.R G) q9 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 D) q39
                             let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
                             have q42 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 qi1) q40 (@Cash.Proof.aj (Scale.R G) q9 q14 q41)
                             have q43 := Cash.Proof.both _ _ _ _ _ _ _ q11 q39 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ qi2 D _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 qi2) (@Cash.Proof.normAtom (Scale.R G) q9 D) (@Cash.Proof.aj _ _ _ _)) q43
                             have q45 := @Cash.Proof.aLeaf (Scale.R G) q9 q38 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                             let q46 := Cash.Proof.leaf ⟨0, 2, 0⟩ q38
                             have q47 := Cash.Proof.left1 _ _ _ _ _ q45 (@Cash.Proof.aj (Scale.R G) q9 q14 q46)
                             let q48 := Cash.Proof.node q14 q46
                             have q49 := Cash.Proof.right1 _ _ _ _ _ q47 (@Cash.Proof.aj (Scale.R G) q9 q15 q48)
                             have q50 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q42 q44 q49) (@Cash.Proof.normAtom (Scale.R G) q9 b) (@Cash.Proof.left0 _ _ q15 q48 _ _ _ (@Cash.Proof.aj _ _ q15 _)
                               (@Cash.Proof.aj _ _ _ q48))
                             let q51 := Cash.Proof.pre q5 1 Cash.Proof.eps
                             have q52 := @Cash.Proof.cLeaf (Scale.R G) q9 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q5) q52
                             let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                             let q55 := Cash.Proof.node q15 q54
                             let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
                             let q57 := Cash.Proof.node q56 q55
                             have q58 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q9 q55 q56) (@Cash.Proof.aj (Scale.R G) q9 q57 q48)
                             have q60 := fun (q36 : q37 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q50 q53 q58) q36
                             have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q9) q53 (@Cash.Proof.azl (Scale.R G) q9 q56)
                             have q64 := fun (q61 : q37 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q62 q61
                             have q65 := And.right (@Cash.Rules.max_rule (Scale.R G) q9 q4 0)
                             have q67 := And.right (@Cash.Rules.abs_rule (Scale.R G) q9 qi1)
                             have q68 := @Cash.Proof.cLeaf (Scale.R G) q9 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 qi1) q68
                             let q70 := Cash.Proof.pre |qi1| 1 Cash.Proof.eps
                             let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q70
                             let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                             have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|qi1|)) q69 (@Cash.Proof.ajs (Scale.R G) q9 q71 q72)
                             have q74 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 (And.left q67)
                             have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q13) rfl
                             have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q70) rfl
                             let q77 := Cash.Proof.leaf ⟨0, 2, 0⟩ q13
                             let q78 := Cash.Proof.leaf ⟨2, 0, 0⟩ q70
                             have q79 := Cash.Proof.mulL _ _ _ _ _ _ q75 q76 (@Cash.Proof.aj (Scale.R G) q9 q77 q78)
                             have q80 := Cash.Proof.hmul _ _ _ _ _ q74 (@Cash.Proof.hpos (Scale.R G) q9 (⟨2, 0, 0⟩) rfl) q79
                             have q81 := And.right (@Cash.Rules.abs_rule (Scale.R G) q9 a)
                             have q82 := @Cash.Proof.cLeaf (Scale.R G) q9 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q83 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 a) q82
                             let q84 := Cash.Proof.pre |a| 1 Cash.Proof.eps
                             let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
                             let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
                             have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|a|)) q83 (@Cash.Proof.ajs (Scale.R G) q9 q85 q86)
                             have q88 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q87 (And.left q81)
                             have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q17) rfl
                             have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q84) rfl
                             let q91 := Cash.Proof.leaf ⟨0, 2, 0⟩ q17
                             let q92 := Cash.Proof.leaf ⟨2, 0, 0⟩ q84
                             have q93 := Cash.Proof.mulL _ _ _ _ _ _ q89 q90 (@Cash.Proof.aj (Scale.R G) q9 q91 q92)
                             have q94 := Cash.Proof.hmul _ _ _ _ _ q88 (@Cash.Proof.hpos (Scale.R G) q9 (⟨2, 0, 0⟩) rfl) q93
                             have q95 := And.right (@Cash.Rules.abs_rule (Scale.R G) q9 qi2)
                             have q96 := @Cash.Proof.cLeaf (Scale.R G) q9 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q97 := Cash.Proof.pre |qi2| 1 Cash.Proof.eps
                             let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ q97
                             let q99 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                             have q100 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|qi2|)) (Cash.Proof.normNeg _ _ _ q12 q96) (@Cash.Proof.ajs (Scale.R G) q9 q98 q99)
                             have q101 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q100 (And.left (And.right q95))
                             have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q10) rfl
                             have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q97) rfl
                             let q104 := Cash.Proof.leaf ⟨2, 0, 0⟩ q10
                             let q105 := Cash.Proof.leaf ⟨2, 0, 0⟩ q97
                             have q106 := Cash.Proof.mulL _ _ _ _ _ _ q102 q103 (@Cash.Proof.aj (Scale.R G) q9 q104 q105)
                             have q107 := Cash.Proof.hmul _ _ _ _ _ q101 (@Cash.Proof.hpos (Scale.R G) q9 (⟨2, 0, 0⟩) rfl) q106
                             have q108 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q94 q107 (@Cash.Proof.right1 _ _ q104 q105 _ _ _ (@Cash.Proof.aj _ _ _ q105) (@Cash.Proof.aj _ _ q104 _))
                             let q109 := Cash.Proof.pre S 1 Cash.Proof.eps
                             have q110 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL (Scale.R G) q9 q109) rfl
                             have q111 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R G) q9 10) (@Cash.Proof.normAtom (Scale.R G) q9 S) q110
                             have q112 := @Cash.Proof.cLeaf (Scale.R G) q9 q109 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                             have q113 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ q3 q5 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q3) (@Cash.Proof.normAtom (Scale.R G) q9 q5) (@Cash.Proof.ajs _ _ _ _))
                               (Cash.Proof.normNeg _ _ _ q111 q112) (@Cash.Proof.aj _ _ _ _)
                             have q115 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q9) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q116 := @Cash.Proof.azr (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
                             have q117 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 D) q115 q116
                             have q118 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q117 d
                             have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q38) rfl
                             have q120 := Cash.Proof.hmul _ _ _ _ _ q118 (@Cash.Proof.hpos (Scale.R G) q9 (⟨5, 0, 0⟩) rfl) q119
                             let q122 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                             let q123 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                             let q124 := Cash.Proof.node q104 q122
                             have q125 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q9 q104 q122) (@Cash.Proof.aj (Scale.R G) q9 q123 q124)
                             let q126 := Cash.Proof.leaf ⟨0, 10, 0⟩ q109
                             let q127 := Cash.Proof.leaf ⟨5, 0, 0⟩ q38
                             let q128 := Cash.Proof.node q126 q105
                             have q129 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q9 q105 q126) (@Cash.Proof.aj (Scale.R G) q9 q127 q128)
                             let q130 := Cash.Proof.node q91 q92
                             let q131 := Cash.Proof.node q127 q128
                             have q132 := Cash.Proof.left1 _ _ _ _ _ q129 (@Cash.Proof.aj (Scale.R G) q9 q130 q131)
                             let q133 := Cash.Proof.node q123 q124
                             have q134 := @Cash.Proof.aj (Scale.R G) q9 q133 (Cash.Proof.node q130 q131)
                             let q136 := Cash.Proof.node q92 q77
                             have q137 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q9 q77 q92) (@Cash.Proof.aj (Scale.R G) q9 q91 q136)
                             let q138 := Cash.Proof.node q105 q78
                             have q139 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q9 q78 q105) (@Cash.Proof.aj (Scale.R G) q9 q126 q138)
                             let q140 := Cash.Proof.node q126 q138
                             have q141 := Cash.Proof.right1 _ _ _ _ _ q139 (@Cash.Proof.aj (Scale.R G) q9 q127 q140)
                             let q142 := Cash.Proof.node q91 q136
                             let q143 := Cash.Proof.node q127 q140
                             have q144 := Cash.Proof.both _ _ _ _ _ _ _ q137 q141 (@Cash.Proof.aj (Scale.R G) q9 q142 q143)
                             have q145 := @Cash.Proof.aj (Scale.R G) q9 q133 (Cash.Proof.node q142 q143)
                             have q147 := @Cash.Proof.cLeaf (Scale.R G) q9 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q148 := Cash.Proof.both _ _ _ _ _ _ _ q147 q82 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q149 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ a b q18 _ _ (@Cash.Proof.normAtom (Scale.R G) q9 a) (@Cash.Proof.normNeg _ _ b q54 _ (@Cash.Proof.normAtom (Scale.R G) q9 b)
                               (@Cash.Proof.cLeaf _ _ _ _ _ rfl)) (@Cash.Proof.ajs _ _ q18 _)) q148
                             have q150 := @Cash.Proof.cLeaf (Scale.R G) q9 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q151 := @Cash.Proof.cLeaf (Scale.R G) q9 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q152 := Cash.Proof.both _ _ _ _ _ _ _ q150 q151 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q153 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|a - b|)) (Cash.Proof.normNeg _ _ _ q149 q152) (@Cash.Proof.right0 _ _ _ q18 _ _ _ (@Cash.Proof.aj _ _ _ _)
                               (@Cash.Proof.aj _ _ _ q18))
                             have q154 := And.right (@Cash.Rules.abs_rule (Scale.R G) q9 (a - b))
                             have q155 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q153 (And.left (And.right q154))
                             have q156 := @Cash.Proof.cLeaf (Scale.R G) q9 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q157 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|a|)) q156
                             let q158 := Cash.Proof.leaf ⟨1, 0, 0⟩ q109
                             let q159 := Cash.Proof.leaf ⟨0, 1, 0⟩ q84
                             have q160 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 S) q157 (@Cash.Proof.ajs (Scale.R G) q9 q158 q159)
                             have q161 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q160 al
                             have q162 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q84) rfl
                             have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q109) rfl
                             let q164 := Cash.Proof.leaf ⟨0, 2, 0⟩ q84
                             let q165 := Cash.Proof.leaf ⟨2, 0, 0⟩ q109
                             have q166 := Cash.Proof.mulL _ _ _ _ _ _ q162 q163 (@Cash.Proof.aj (Scale.R G) q9 q164 q165)
                             have q167 := Cash.Proof.hmul _ _ _ _ _ q161 (@Cash.Proof.hpos (Scale.R G) q9 (⟨2, 0, 0⟩) rfl) q166
                             let q168 := Cash.Proof.pre |a - b| 1 Cash.Proof.eps
                             have q169 := @Cash.Proof.cLeaf (Scale.R G) q9 q168 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q170 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|a - b|)) q169
                             let q171 := Cash.Proof.leaf ⟨0, 1, 0⟩ q168
                             have q172 := @Cash.Proof.ajs (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) q171
                             have q173 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 D) q170 q172
                             have q174 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q173 eb
                             have q175 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q167 q174 (@Cash.Proof.right1 _ _ q171 _ _ _ _ (@Cash.Proof.left1 _ _ q164 q165 _ _ _ (@Cash.Proof.ajs _ _ q165 _) (@Cash.Proof.aj _ _ q164 _))
                               (@Cash.Proof.aj _ _ q171 _))
                             have q176 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q155 q175 (@Cash.Proof.both _ _ _ q18 q171 _ _ _ _ (@Cash.Proof.left0 _ _ _ _ q171 _ _ q169 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.right0 _ _ q164 _ q18 _ _
                               (@Cash.Proof.aj _ _ q18 q164) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                             have q177 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ S D q158 q41 _ (@Cash.Proof.normAtom (Scale.R G) q9 S) q40 (@Cash.Proof.ajs _ _ q158 q41)) s
                             have q178 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q38) rfl
                             have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q109) rfl
                             let q180 := Cash.Proof.leaf ⟨0, 4, 0⟩ q38
                             have q181 := @Cash.Proof.aj (Scale.R G) q9 q180 (Cash.Proof.leaf ⟨4, 0, 0⟩ q109)
                             have q182 := Cash.Proof.hmul _ _ _ _ _ q177 (@Cash.Proof.hpos (Scale.R G) q9 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q178 q179 q181)
                             have q183 := @Cash.Proof.cLeaf (Scale.R G) q9 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q184 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|qi2|)) q183
                             let q185 := Cash.Proof.leaf ⟨0, 1, 0⟩ q97
                             have q186 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 S) q184 (@Cash.Proof.aj (Scale.R G) q9 q158 q185)
                             have q187 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q186 qi4
                             have q188 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q97) rfl
                             let q189 := Cash.Proof.leaf ⟨0, 2, 0⟩ q97
                             have q190 := Cash.Proof.mulL _ _ _ _ _ _ q163 q188 (@Cash.Proof.aj (Scale.R G) q9 q165 q189)
                             have q191 := Cash.Proof.hmul _ _ _ _ _ q187 (@Cash.Proof.hpos (Scale.R G) q9 (⟨2, 0, 0⟩) rfl) q190
                             have q192 := @Cash.Proof.cLeaf (Scale.R G) q9 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q193 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|qi1|)) q192
                             let q194 := Cash.Proof.leaf ⟨0, 1, 0⟩ q70
                             have q195 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 S) q193 (@Cash.Proof.aj (Scale.R G) q9 q158 q194)
                             have q196 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q195 qi3
                             have q197 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q70) rfl
                             let q198 := Cash.Proof.leaf ⟨0, 2, 0⟩ q70
                             have q199 := Cash.Proof.mulL _ _ _ _ _ _ q163 q197 (@Cash.Proof.aj (Scale.R G) q9 q165 q198)
                             have q200 := Cash.Proof.hmul _ _ _ _ _ q196 (@Cash.Proof.hpos (Scale.R G) q9 (⟨2, 0, 0⟩) rfl) q199
                             have q201 := @Cash.Proof.aLeaf (Scale.R G) q9 q109 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                             have q202 := Cash.Proof.both _ _ _ _ _ _ _ q201 (@Cash.Proof.aj (Scale.R G) q9 q189 q198) (@Cash.Proof.aj _ _ _ _)
                             have q203 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q191 q200 q202
                             have q205 := @Cash.Proof.aLeaf (Scale.R G) q9 q109 (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) rfl
                             let q206 := Cash.Proof.node q189 q198
                             have q207 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨8, 0, 0⟩ q109) q206
                             let q208 := Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ q109) q206
                             have q209 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q205 q207) (@Cash.Proof.aj (Scale.R G) q9 q180 q208)
                             let q210 := Cash.Proof.node q180 q208
                             have q211 := Cash.Proof.right1 _ _ _ _ _ q209 (@Cash.Proof.aj (Scale.R G) q9 q19 q210)
                             have q212 := @Cash.Proof.aj (Scale.R G) q9 q26 (Cash.Proof.node q19 q210)
                             have q214 := @Cash.Proof.aLeaf (Scale.R G) q9 q17 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q215 := Cash.Proof.both _ _ _ _ _ _ _ q214 (@Cash.Proof.aj (Scale.R G) q9 q164 q14) (@Cash.Proof.aj _ _ _ _)
                             have q216 := @Cash.Proof.aLeaf (Scale.R G) q9 q38 (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
                             have q217 := @Cash.Proof.aLeaf (Scale.R G) q9 q109 (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                             let q218 := Cash.Proof.leaf ⟨10, 0, 0⟩ q109
                             let q219 := Cash.Proof.node q218 q206
                             have q220 := @Cash.Proof.right0 (Scale.R G) _ (Cash.Proof.leaf ⟨8, 0, 0⟩ q109) q206 q165 q218 q219 q217 (@Cash.Proof.aj (Scale.R G) q9 q218 q206)
                             have q221 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨0, 3, 0⟩ q38) q219
                             let q222 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q17) (Cash.Proof.node q164 q14)
                             let q223 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 0⟩ q38) q219
                             have q224 := Cash.Proof.both _ _ _ _ _ _ _ q215 (Cash.Proof.both _ _ _ _ _ _ _ q216 q220 q221) (@Cash.Proof.aj (Scale.R G) q9 q222 q223)
                             let q225 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                             let q226 := Cash.Proof.node q25 q225
                             have q227 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q9 q225 q25) (@Cash.Proof.aj (Scale.R G) q9 q15 q226)
                             have q228 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q15 q226) (Cash.Proof.node q222 q223)
                             have q230 := @Cash.Proof.aLeaf (Scale.R G) q9 q10 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q231 := Cash.Proof.right0 _ _ _ _ _ q23 (@Cash.Proof.azl (Scale.R G) q9 q225)
                             have q232 := Cash.Proof.both _ _ _ _ _ _ _ q230 q231 (@Cash.Proof.aj (Scale.R G) q9 q99 q225)
                             have q233 := @Cash.Proof.aj (Scale.R G) q9 q123 (Cash.Proof.node q99 q225)
                             have q234 := @Cash.Proof.aLeaf (Scale.R G) q9 q38 (⟨5, 0, 0⟩) (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q235 := @Cash.Proof.cLeaf (Scale.R G) q9 q109 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                             have q236 := @Cash.Proof.cLeaf (Scale.R G) q9 q97 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                             have q237 := @Cash.Proof.cLeaf (Scale.R G) q9 q70 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                             have q238 := Cash.Proof.both _ _ _ _ _ _ _ q236 q237 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q239 := Cash.Proof.both _ _ _ _ _ _ _ q235 q238 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q240 := @Cash.Proof.azr (Scale.R G) q9 (Cash.Proof.leaf ⟨2, 0, 0⟩ q38)
                             have q241 := @Cash.Proof.both (Scale.R G) _ q127 q140 (Cash.Proof.leaf ⟨0, 3, 0⟩ q38) q219 (Cash.Proof.leaf ⟨2, 0, 0⟩ q38) Cash.Proof.z (Cash.Proof.leaf ⟨2, 0, 0⟩ q38) q234 q239 q240
                             have q242 := @Cash.Proof.aj (Scale.R G) q9 q72 (Cash.Proof.leaf ⟨2, 0, 0⟩ q38)
                             have q243 := @Cash.Proof.cLeaf (Scale.R G) q9 q17 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q244 := @Cash.Proof.cLeaf (Scale.R G) q9 q84 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                             have q245 := @Cash.Proof.aLeaf (Scale.R G) q9 q13 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q246 := Cash.Proof.both _ _ _ _ _ _ _ q244 q245 (@Cash.Proof.azl (Scale.R G) q9 q72)
                             have q247 := Cash.Proof.both _ _ _ _ _ _ _ q243 q246 (@Cash.Proof.azl (Scale.R G) q9 q72)
                             have q248 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q232 q233) (Cash.Proof.both _ _ _ _ _ _ _ q247 q241 q242) (@Cash.Proof.aj _ _ _ _)
                             let q253 := Cash.Proof.node q99 q122
                             have q254 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q9 q99 q122) (@Cash.Proof.aj (Scale.R G) q9 q123 q253)
                             let q255 := Cash.Proof.leaf ⟨7, 0, 0⟩ q38
                             let q256 := Cash.Proof.node q126 q98
                             have q257 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q9 q98 q126) (@Cash.Proof.aj (Scale.R G) q9 q255 q256)
                             let q258 := Cash.Proof.node q86 q85
                             let q259 := Cash.Proof.node q255 q256
                             have q260 := Cash.Proof.left1 _ _ _ _ _ q257 (@Cash.Proof.aj (Scale.R G) q9 q258 q259)
                             let q261 := Cash.Proof.node q123 q253
                             have q262 := @Cash.Proof.aj (Scale.R G) q9 q261 (Cash.Proof.node q258 q259)
                             have q263 := Cash.Proof.hadd _ _ _ _ _ q88 q101 (@Cash.Proof.right1 _ _ q99 q98 q258 _ _ (@Cash.Proof.aj _ _ q258 q98) (@Cash.Proof.aj _ _ q99 _))
                             have q264 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q38) rfl
                             have q265 := Cash.Proof.hmul _ _ _ _ _ q118 (@Cash.Proof.hpos (Scale.R G) q9 (⟨7, 0, 0⟩) rfl) q264
                             let q268 := Cash.Proof.node q85 q72
                             have q269 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q9 q72 q85) (@Cash.Proof.aj (Scale.R G) q9 q86 q268)
                             let q270 := Cash.Proof.node q98 q71
                             have q271 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q9 q71 q98) (@Cash.Proof.aj (Scale.R G) q9 q126 q270)
                             let q272 := Cash.Proof.node q126 q270
                             have q273 := Cash.Proof.right1 _ _ _ _ _ q271 (@Cash.Proof.aj (Scale.R G) q9 q255 q272)
                             let q274 := Cash.Proof.node q86 q268
                             let q275 := Cash.Proof.node q255 q272
                             have q276 := Cash.Proof.both _ _ _ _ _ _ _ q269 q273 (@Cash.Proof.aj (Scale.R G) q9 q274 q275)
                             have q277 := @Cash.Proof.aj (Scale.R G) q9 q261 (Cash.Proof.node q274 q275)
                             have q279 := @Cash.Proof.aLeaf (Scale.R G) q9 q109 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q280 := Cash.Proof.both _ _ _ _ _ _ _ q279 (@Cash.Proof.aj (Scale.R G) q9 q185 q194) (@Cash.Proof.aj _ _ q165 _)
                             let q281 := Cash.Proof.node q185 q194
                             let q282 := Cash.Proof.node q165 q281
                             have q283 := @Cash.Proof.aj (Scale.R G) q9 q26 (Cash.Proof.node q19 q282)
                             have q284 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q9 q19 q282) q283
                             have q286 := @Cash.Proof.aLeaf (Scale.R G) q9 q109 (⟨7, 0, 0⟩) (⟨2, 0, 0⟩) (⟨9, 0, 0⟩) rfl
                             have q287 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨9, 0, 0⟩ q109) q281
                             let q288 := Cash.Proof.node (Cash.Proof.leaf ⟨9, 0, 0⟩ q109) q281
                             have q289 := @Cash.Proof.right0 (Scale.R G) _ q165 q281 (Cash.Proof.leaf ⟨7, 0, 0⟩ q109) (Cash.Proof.leaf ⟨9, 0, 0⟩ q109) q288 q286 q287
                             let q290 := Cash.Proof.leaf ⟨0, 7, 0⟩ q38
                             have q291 := Cash.Proof.left1 _ _ _ _ _ q289 (@Cash.Proof.aj (Scale.R G) q9 q290 q288)
                             let q292 := Cash.Proof.node q290 q288
                             have q293 := Cash.Proof.right1 _ _ _ _ _ q291 (@Cash.Proof.aj (Scale.R G) q9 q19 q292)
                             have q294 := @Cash.Proof.aj (Scale.R G) q9 q26 (Cash.Proof.node q19 q292)
                             let q296 := Cash.Proof.node q159 q14
                             have q297 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q9 q159 q14) (@Cash.Proof.aj (Scale.R G) q9 q18 q296)
                             have q298 := @Cash.Proof.aLeaf (Scale.R G) q9 q109 (⟨1, 0, 0⟩) (⟨9, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                             let q299 := Cash.Proof.node q218 q281
                             have q300 := @Cash.Proof.right0 (Scale.R G) _ (Cash.Proof.leaf ⟨9, 0, 0⟩ q109) q281 q158 q218 q299 q298 (@Cash.Proof.aj (Scale.R G) q9 q218 q281)
                             have q301 := Cash.Proof.right1 _ _ _ _ _ q300 (@Cash.Proof.aj (Scale.R G) q9 q290 q299)
                             let q302 := Cash.Proof.node q18 q296
                             let q303 := Cash.Proof.node q290 q299
                             have q304 := Cash.Proof.both _ _ _ _ _ _ _ q297 q301 (@Cash.Proof.aj (Scale.R G) q9 q302 q303)
                             have q305 := @Cash.Proof.aj (Scale.R G) q9 q26 (Cash.Proof.node q302 q303)
                             have q307 := Cash.Proof.both _ _ _ _ _ _ _ q11 q23 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q308 := @Cash.Proof.left1 (Scale.R G) _ q123 q253 q26 Cash.Proof.z q123 q307 (@Cash.Proof.azr (Scale.R G) q9 q123)
                             have q309 := @Cash.Proof.cLeaf (Scale.R G) q9 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q310 := Cash.Proof.both _ _ _ _ _ _ _ q156 q309 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q311 := Cash.Proof.both _ _ _ _ _ _ _ q151 q310 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q312 := @Cash.Proof.cLeaf (Scale.R G) q9 q38 (⟨7, 0, 0⟩) (⟨0, 7, 0⟩) rfl
                             have q313 := Cash.Proof.both _ _ _ _ _ _ _ q183 q192 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q314 := Cash.Proof.both _ _ _ _ _ _ _ q235 q313 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q315 := Cash.Proof.both _ _ _ _ _ _ _ q312 q314 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q316 := @Cash.Proof.both (Scale.R G) _ q274 q275 q302 q303 Cash.Proof.z Cash.Proof.z Cash.Proof.z q311 q315 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q317 := @Cash.Proof.both (Scale.R G) _ q261 (Cash.Proof.node q274 q275) q26 (Cash.Proof.node q302 q303) q123 Cash.Proof.z q123 q308 q316 (@Cash.Proof.azr (Scale.R G) q9 q123)
                             have q319 := @Cash.Proof.cLeaf (Scale.R G) q9 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q323 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q3) (@Cash.Proof.normNeg _ _ q2 _ _ q21 (@Cash.Proof.both _ _ q15 q19 q99 _ _ _ _ q96
                               (@Cash.Proof.both _ _ q18 q14 q86 q72 _ _ _ q82 q68 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z))) (@Cash.Proof.right0 _ _ q99 _ q122 q253 _
                               (@Cash.Proof.ajs _ _ q122 q99) (@Cash.Proof.aj _ _ q253 _))
                             have q324 := And.left (@Cash.Rules.max_rule (Scale.R G) q9 q2 0)
                             have q325 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q323 q324
                             have q326 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 0⟩) (⟨11, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q38) rfl
                             have q327 := Cash.Proof.hmul _ _ _ _ _ q118 (@Cash.Proof.hpos (Scale.R G) q9 (⟨11, 0, 0⟩) rfl) q326
                             have q329 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q38) rfl
                             have q330 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q109) rfl
                             have q331 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨0, 10, 0⟩ q38) q218
                             have q332 := Cash.Proof.hmul _ _ _ _ _ q177 (@Cash.Proof.hpos (Scale.R G) q9 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q329 q330 q331)
                             let q333 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 10, 0⟩ q38) q218
                             have q335 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q38) rfl
                             have q336 := Cash.Proof.hmul _ _ _ _ _ q118 (@Cash.Proof.hpos (Scale.R G) q9 (⟨10, 0, 0⟩) rfl) q335
                             have q338 := Cash.Proof.left1 _ _ _ _ _ q23 (@Cash.Proof.azr (Scale.R G) q9 q123)
                             have q339 := @Cash.Proof.cLeaf (Scale.R G) q9 q38 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                             have q340 := Cash.Proof.both _ _ _ _ _ _ _ q339 q235 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q341 := Cash.Proof.both _ _ _ _ _ _ _ q338 q340 (@Cash.Proof.azr (Scale.R G) q9 q123)
                             let q346 := Cash.Proof.node q122 q54
                             have q347 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q9 q122 q54) (@Cash.Proof.aj (Scale.R G) q9 q15 q346)
                             let q348 := Cash.Proof.node q15 q346
                             have q349 := Cash.Proof.both _ _ _ _ _ _ _ q52 q347 (@Cash.Proof.azl (Scale.R G) q9 q348)
                             let q350 := Cash.Proof.node q46 q126
                             have q351 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q9 q126 q46) (@Cash.Proof.aj (Scale.R G) q9 q14 q350)
                             have q352 := @Cash.Proof.aj (Scale.R G) q9 q348 (Cash.Proof.node q14 q350)
                             let q354 := Cash.Proof.node q15 q171
                             have q355 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q9 q171 q15) (@Cash.Proof.aj (Scale.R G) q9 q354 q346)
                             have q356 := @Cash.Proof.aLeaf (Scale.R G) q9 q38 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q357 := Cash.Proof.right0 _ _ _ _ _ q356 (@Cash.Proof.aj (Scale.R G) q9 q41 q126)
                             let q358 := Cash.Proof.node q41 q126
                             have q359 := Cash.Proof.right1 _ _ _ _ _ q357 (@Cash.Proof.aj (Scale.R G) q9 q14 q358)
                             let q360 := Cash.Proof.node q354 q346
                             have q361 := @Cash.Proof.aj (Scale.R G) q9 q360 (Cash.Proof.node q14 q358)
                             have q363 := @Cash.Proof.aLeaf (Scale.R G) q9 q38 (⟨11, 0, 0⟩) (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) rfl
                             have q364 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨10, 0, 0⟩ q38) q126
                             let q365 := Cash.Proof.node (Cash.Proof.leaf ⟨10, 0, 0⟩ q38) q126
                             have q366 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q363 q364) (@Cash.Proof.aj (Scale.R G) q9 q14 q365)
                             have q367 := @Cash.Proof.aj (Scale.R G) q9 q360 (Cash.Proof.node q14 q365)
                             have q369 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q22) (@Eq.refl Bool true)
                             have q371 := @Cash.Proof.ajs (Scale.R G) q9 q333 (Cash.Proof.leaf ⟨0, 2, 0⟩ q22)
                             have q374 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q9 q14 q18) q340 (@Cash.Proof.azr (Scale.R G) q9 q19)
                             have q375 := @Cash.Proof.cLeaf (Scale.R G) q9 q168 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q376 := Cash.Proof.left1 _ _ _ _ _ q375 (@Cash.Proof.azr (Scale.R G) q9 q15)
                             have q377 := @Cash.Proof.aLeaf (Scale.R G) q9 q22 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q378 := @Cash.Proof.both (Scale.R G) _ q122 q54 (Cash.Proof.leaf ⟨0, 2, 0⟩ q22) q225 q25 Cash.Proof.z q25 q377 q150 (@Cash.Proof.azr (Scale.R G) q9 q25)
                             have q379 := Cash.Proof.both _ _ _ _ _ _ _ q376 q378 (@Cash.Proof.aj (Scale.R G) q9 q15 q25)
                             have q380 := Cash.Proof.both _ _ _ _ _ _ _ q379 q374 (@Cash.Proof.aj (Scale.R G) q9 q26 q19)
                             have q385 := fun (q1 : ¬q3 + q5 ≤ 10 * S) => have q114 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q113 (@Cash.Proof.negLE _ _ _ _ q1) :); have q121 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q114 q120
                               (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) :); have q135 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q108 q121
                               (Cash.Proof.both _ _ _ _ _ _ _ q125 q132 q134) :); have q146 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q80 q135 (Cash.Proof.right1 _ _ _ _ _ q144 q145) :);
                               have q266 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q114 q265 (@Cash.Proof.left1 _ _ _ q126 q255 _ _ (@Cash.Proof.ajs _ _ q126 q255) (@Cash.Proof.aj _ _ _ _)) :);
                               have q267 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q263 q266 (Cash.Proof.both _ _ _ _ _ _ _ q254 q260 q262) :); have q278 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q74 q267
                               (Cash.Proof.right1 _ _ _ _ _ q276 q277) :); have q321 := (fun (q35 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q26 q19)) => have q204 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q35 q203
                               (@Cash.Proof.left1 _ _ q26 q19 _ _ _ (@Cash.Proof.aj _ _ q19 _) (@Cash.Proof.aj _ _ q26 _)) :); have q213 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q182 q204
                               (Cash.Proof.right1 _ _ _ _ _ q211 q212) :); have q229 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q176 q213 (Cash.Proof.both _ _ _ _ _ _ _ q227 q224 q228) :);
                               have q249 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q146 q229 q248 :); have q251 := (fun (q66 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q57 q48)) =>
                               have q250 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q66 q249 (@Cash.Proof.both _ _ q57 q48 _ _ _ _ _ (@Cash.Proof.both _ _ q56 q55 q123 _ _ _ _ (@Cash.Proof.cLeaf _ _ q51 _ _ rfl)
                               (@Cash.Proof.both _ _ q15 q54 q99 q225 _ _ _ q96 q150 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) (@Cash.Proof.both _ _ q14 q46 q72 _ _ _ _ q68
                               (@Cash.Proof.cLeaf _ _ q38 _ _ rfl) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q250 :) :); have q252 := (Or.resolve_left
                               (Or.imp q60 q64 (And.right q65)) q251 :); have q285 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q35 (Cash.Proof.hadd _ _ _ _ _ q187 q196 q280) q284 :);
                               have q295 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hmul _ _ _ _ _ _ _ q177 (@Cash.Proof.hpos (Scale.R G) q9 (⟨7, 0, 0⟩) rfl) (@Cash.Proof.mulL _ _ q41 q158 _ _ _ _
                               (@Cash.Proof.mLeaf _ _ q38 _ q38 _ _ _ (@Cash.Proof.epsR (Scale.R G) q9 q38) rfl) (@Cash.Proof.mLeaf _ _ q109 _ q109 _ _ _ (@Cash.Proof.epsR (Scale.R G) q9 q109) rfl) (@Cash.Proof.aj _ _ _ _))) q285
                               (Cash.Proof.right1 _ _ _ _ _ q293 q294) :); have q306 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q161 q295 (Cash.Proof.right1 _ _ _ _ _ q304 q305) :);
                               have q318 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q278 q306 q317 :); have q320 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q252 q318 q319 :); (Cash.Proof.hfalse q320 :) :);
                               have q337 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q336 q114 (@Cash.Proof.right1 _ _ _ q126 _ _ _ (@Cash.Proof.aj _ _ _ q126) (@Cash.Proof.aj _ _ _ _)) :); have q383 := (fun
                               (q322 : Cash.Proof.Holds Cash.Proof.Kind.eq q25) => have q334 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q332 q322 (@Cash.Proof.ajs (Scale.R G) q9 q333 q25) :);
                               have q342 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q337 q334 q341 :); have q344 := (fun (q328 : Cash.Proof.Holds Cash.Proof.Kind.eq q56) =>
                               have q343 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q328 q342 q319 :); (Cash.Proof.hfalse q343 :) :); have q345 := (Or.resolve_right (Or.imp q60 q64 (And.right q65)) q344 :);
                               have q353 := (Cash.Proof.hadd _ _ _ _ _ q114 q345 (Cash.Proof.both _ _ _ _ _ _ _ q349 q351 q352) :); have q362 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q174 q353
                               (Cash.Proof.both _ _ _ _ _ _ _ q355 q359 q361) :); have q368 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q327 q362 (Cash.Proof.right1 _ _ _ _ _ q366 q367) :);
                               have q370 := (@Cash.Proof.heqMul (Scale.R G) _ q25 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ q22) q322 q369 :);
                               have q372 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q332 q370 q371 :); have q373 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q155 q372 (@Cash.Proof.both _ _ _ q18 _ q333 _ _ _
                               (@Cash.Proof.left1 _ _ _ q225 _ _ _ (@Cash.Proof.ajs _ _ q225 _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ q18 q333) (@Cash.Proof.aj _ _ _ _)) :);
                               have q381 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q368 q373 q380 :); have q382 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q325 q381 (@Cash.Proof.both _ _ q253 _ q26 q19 _ _ _ q307
                               (@Cash.Proof.both _ _ q86 q72 q18 q14 _ _ _ q151 q309 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q382 :) :);
                               (Or.elim (Or.imp q29 q33 (And.right q34)) q321 q383 :)
                             exact Classical.byContradiction q385)
                          | (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 _ _
                             let q2 := qi1 - qi2 + a
                             let q3 := max q2 0
                             let q4 := qi1 + -D - (qi2 + D) + b
                             let q5 := max q4 0
                             have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                             have q8 := @Scale.instIsStrictOrderedRingR G
                             let q9 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q8 }
                             let q10 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                             have q11 := @Cash.Proof.cLeaf (Scale.R G) q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 qi2) q11
                             let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                             let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                             have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 qi1) q12 (@Cash.Proof.ajs (Scale.R G) q9 q13 q14)
                             let q16 := Cash.Proof.pre a 1 Cash.Proof.eps
                             have q17 := @Cash.Proof.ajs (Scale.R G) q9 q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
                             let q18 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q13
                             have q19 := Cash.Proof.left1 _ _ _ _ _ q17 (@Cash.Proof.aj (Scale.R G) q9 q14 q18)
                             have q20 := Cash.Proof.normAdd _ _ _ _ _ q15 (@Cash.Proof.normAtom (Scale.R G) q9 a) q19
                             let q21 := Cash.Proof.pre q3 1 Cash.Proof.eps
                             have q22 := @Cash.Proof.cLeaf (Scale.R G) q9 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q3) q22
                             let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
                             let q25 := Cash.Proof.node q14 q24
                             have q26 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q9 q14 q24) (@Cash.Proof.aj (Scale.R G) q9 q25 q18)
                             have q28 := fun (q7 : max q2 0 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q20 q23 q26) q7
                             have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q9) q23 (@Cash.Proof.azl (Scale.R G) q9 q24)
                             have q32 := fun (q29 : max q2 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q30 q29
                             have q33 := And.right (@Cash.Rules.max_rule (Scale.R G) q9 q2 0)
                             have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q9) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             let q36 := Cash.Proof.pre D 1 Cash.Proof.eps
                             have q37 := @Cash.Proof.azr (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
                             have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 D) q35 q37
                             have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 d
                             let q40 := Cash.Proof.pre |a - b| 1 Cash.Proof.eps
                             have q41 := @Cash.Proof.cLeaf (Scale.R G) q9 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|a - b|)) q41
                             let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                             have q44 := @Cash.Proof.ajs (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36) q43
                             have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 D) q42 q44
                             have q46 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q45 eb
                             have q47 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL (Scale.R G) q9 q36) rfl
                             have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R G) q9 4) (@Cash.Proof.normAtom (Scale.R G) q9 D) q47
                             have q49 := @Cash.Proof.cLeaf (Scale.R G) q9 q36 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                             let q50 := Cash.Proof.pre q5 1 Cash.Proof.eps
                             have q51 := @Cash.Proof.cLeaf (Scale.R G) q9 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q5) q51
                             let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
                             let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
                             have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q3) q52 (@Cash.Proof.ajs (Scale.R G) q9 q53 q54)
                             have q56 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q54 q53) (Cash.Proof.leaf ⟨0, 4, 0⟩ q36)
                             have q57 := Cash.Proof.normSub _ _ _ _ _ q55 (Cash.Proof.normNeg _ _ _ q48 q49) q56
                             have q59 := @Cash.Proof.cLeaf (Scale.R G) q9 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 D) q59
                             let q61 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
                             have q62 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 qi1) q60 (@Cash.Proof.aj (Scale.R G) q9 q13 q61)
                             have q63 := Cash.Proof.both _ _ _ _ _ _ _ q11 q59 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ qi2 D _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 qi2) (@Cash.Proof.normAtom (Scale.R G) q9 D) (@Cash.Proof.aj _ _ _ _)) q63
                             have q65 := @Cash.Proof.aLeaf (Scale.R G) q9 q36 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                             let q66 := Cash.Proof.leaf ⟨0, 2, 0⟩ q36
                             have q67 := Cash.Proof.left1 _ _ _ _ _ q65 (@Cash.Proof.aj (Scale.R G) q9 q13 q66)
                             have q68 := @Cash.Proof.aj (Scale.R G) q9 q14 (Cash.Proof.node q13 q66)
                             have q69 := Cash.Proof.normSub _ _ _ _ _ q62 q64 (Cash.Proof.right1 _ _ _ _ _ q67 q68)
                             have q70 := Cash.Proof.normAdd _ _ _ _ _ q69 (@Cash.Proof.normAtom (Scale.R G) q9 b) (@Cash.Proof.left0 _ _ q14 _ _ _ _ (@Cash.Proof.aj _ _ q14 _) (@Cash.Proof.aj _ _ _ _))
                             have q71 := @Cash.Proof.cLeaf (Scale.R G) q9 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q72 := Cash.Proof.pre b 1 Cash.Proof.eps
                             have q73 := @Cash.Proof.cLeaf (Scale.R G) q9 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q74 := Cash.Proof.both _ _ _ _ _ _ _ q71 q73 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q75 := @Cash.Proof.cLeaf (Scale.R G) q9 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q76 := @Cash.Proof.cLeaf (Scale.R G) q9 q36 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q77 := Cash.Proof.both _ _ _ _ _ _ _ q75 q76 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q78 := Cash.Proof.both _ _ _ _ _ _ _ q74 q77 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q79 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q5) (Cash.Proof.normNeg _ _ _ q70 q78) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                             have q80 := @And.left (q4 ≤ max q4 0) (0 ≤ max q4 0 ∧ (max q4 0 = q4 ∨ max q4 0 = 0)) (@Cash.Rules.max_rule (Scale.R G) q9 q4 0)
                             have q81 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q79 q80
                             have q82 := @Cash.Proof.cLeaf (Scale.R G) q9 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q83 := @Cash.Proof.aj (Scale.R G) q9 q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
                             let q84 := Cash.Proof.node q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
                             have q85 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q84
                             let q86 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q84
                             have q87 := Cash.Proof.both _ _ _ _ _ _ _ q82 (Cash.Proof.right1 _ _ _ _ _ q83 q85) (@Cash.Proof.azl (Scale.R G) q9 q86)
                             have q88 := @Cash.Proof.aLeaf (Scale.R G) q9 q36 (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                             let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                             have q90 := Cash.Proof.right1 _ _ _ _ _ q88 (@Cash.Proof.aj (Scale.R G) q9 q89 q66)
                             have q91 := @Cash.Proof.aj (Scale.R G) q9 q86 (Cash.Proof.node q89 q66)
                             have q93 := @Cash.Proof.aLeaf (Scale.R G) q9 q36 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                             let q94 := Cash.Proof.node q43 q61
                             have q95 := @Cash.Proof.left1 (Scale.R G) _ q43 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36) q66 q61 q94 q93 (@Cash.Proof.aj (Scale.R G) q9 q43 q61)
                             have q96 := Cash.Proof.right1 _ _ _ _ _ q95 (@Cash.Proof.aj (Scale.R G) q9 q89 q94)
                             have q97 := @Cash.Proof.aj (Scale.R G) q9 q86 (Cash.Proof.node q89 q94)
                             have q99 := @Cash.Proof.cLeaf (Scale.R G) q9 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q100 := @Cash.Proof.cLeaf (Scale.R G) q9 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q101 := Cash.Proof.both _ _ _ _ _ _ _ q99 q100 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q102 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ a b _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 a) (@Cash.Proof.normNeg _ _ b _ _ (@Cash.Proof.normAtom (Scale.R G) q9 b) q73)
                               (@Cash.Proof.ajs _ _ _ _)) q101
                             let q103 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                             have q104 := @Cash.Proof.ajs (Scale.R G) q9 q103 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                             let q105 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
                             have q106 := @Cash.Proof.aj (Scale.R G) q9 q105 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) q103)
                             have q107 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|a - b|)) q102 (Cash.Proof.right1 _ _ _ _ _ q104 q106)
                             have q108 := And.right (@Cash.Rules.abs_rule (Scale.R G) q9 (a - b))
                             have q109 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q107 (And.left q108)
                             let q110 := Cash.Proof.node q24 q105
                             have q111 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q9 q105 q24) (@Cash.Proof.aj (Scale.R G) q9 q14 q110)
                             have q112 := @Cash.Proof.cLeaf (Scale.R G) q9 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q113 := Cash.Proof.right0 _ _ _ _ _ q112 (@Cash.Proof.azl (Scale.R G) q9 q13)
                             have q114 := @Cash.Proof.left0 (Scale.R G) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) q103 q18 q13 (Cash.Proof.node q13 q103) q113 (@Cash.Proof.aj (Scale.R G) q9 q13 q103)
                             have q115 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q14 q110) (Cash.Proof.node q13 q103)
                             have q117 := Cash.Proof.both _ _ _ _ _ _ _ q22 q99 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q118 := Cash.Proof.both _ _ _ _ _ _ _ q11 q117 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q119 := @Cash.Proof.cLeaf (Scale.R G) q9 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q120 := @Cash.Proof.cLeaf (Scale.R G) q9 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q121 := Cash.Proof.left0 _ _ _ _ _ q120 (@Cash.Proof.azl (Scale.R G) q9 q61)
                             have q122 := @Cash.Proof.both (Scale.R G) _ q89 q94 q13 q103 Cash.Proof.z q61 q61 q119 q121 (@Cash.Proof.azl (Scale.R G) q9 q61)
                             have q123 := @Cash.Proof.both (Scale.R G) _ q86 (Cash.Proof.node q89 q94) (Cash.Proof.node q14 q110) (Cash.Proof.node q13 q103) Cash.Proof.z q61 q61 q118 q122 (@Cash.Proof.azl (Scale.R G) q9 q61)
                             have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q36) rfl
                             have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR (Scale.R G) q9 q50) (@Eq.refl Bool true)
                             have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR (Scale.R G) q9 q21) (@Eq.refl Bool true)
                             let q131 := Cash.Proof.leaf ⟨0, 1, 3⟩ q50
                             let q132 := Cash.Proof.leaf ⟨1, 0, 3⟩ q21
                             have q133 := Cash.Proof.mulL _ _ _ _ _ _ q129 q130 (@Cash.Proof.aj (Scale.R G) q9 q131 q132)
                             have q134 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q131 q132) q61
                             have q136 := And.right (@Cash.Rules.max_rule (Scale.R G) q9 q4 0)
                             have q137 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q5 _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q5) q35 (@Cash.Proof.azr _ _ _)) (And.left q136)
                             have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR (Scale.R G) q9 q50) rfl
                             have q139 := @Cash.Proof.hmul (Scale.R G) _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) (Cash.Proof.leaf ⟨1, 0, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 3⟩ q50) q137 (@Cash.Proof.hpos
                               (Scale.R G) q9 (⟨1, 0, 3⟩) rfl) q138
                             have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR (Scale.R G) q9 q21) rfl
                             have q142 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 3⟩ q50) (Cash.Proof.leaf ⟨0, 1, 3⟩ q21)
                             have q148 := fun (q1 : ¬q3 - q5 ≤ 4 * D) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q57 (@Cash.Proof.negLE _ _ _ _ q1) :); have q92 := (Cash.Proof.hadd _ _ _ _ _ q58 q81
                               (Cash.Proof.both _ _ _ _ _ _ _ q87 q90 q91) :); have q98 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q46 q92 (Cash.Proof.right1 _ _ _ _ _ q96 q97) :); have q126 := (fun
                               (q34 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q25 q18)) => have q116 := (Cash.Proof.hadd _ _ _ _ _ q109 q34 (Cash.Proof.both _ _ _ _ _ _ _ q111 q114 q115) :);
                               have q124 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q98 q116 q123 :); have q125 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q124 q59 :); (Cash.Proof.hfalse q125 :) :);
                               have q135 := (Cash.Proof.hmul _ _ _ _ _ q58 (@Cash.Proof.hpos (Scale.R G) q9 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q133 q128 q134) :); have q146 := (fun
                               (q127 : Cash.Proof.Holds Cash.Proof.Kind.eq q24) => have q141 := (@Cash.Proof.heqMul (Scale.R G) _ q24 (Cash.Proof.leaf ⟨1, 0, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 3⟩ q21) q127 q140 :);
                               have q143 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q139 q141 q142 :); have q144 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q135 q143 (@Cash.Proof.left0 _ _ _ q61 _ _ q61
                               (@Cash.Proof.both _ _ q131 q132 _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q50 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q21 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z))
                               (@Cash.Proof.azl (Scale.R G) q9 q61)) :); have q145 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q144 q59 :); (Cash.Proof.hfalse q145 :) :); (Or.elim (Or.imp q28 q32 (And.right q33)) q126 q146 :)
                             exact Classical.byContradiction q148)
                          | (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 _ _
                             let q2 := max (qi1 - qi2 + a) 0
                             let q3 := qi1 + -D - (qi2 + D) + b
                             let q4 := max q3 0
                             have q6 := @Scale.instIsStrictOrderedRingR G
                             let q7 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
                             let q8 := max q3 0
                             let q9 := Cash.Proof.pre D 1 Cash.Proof.eps
                             have q10 := @Cash.Proof.cLeaf (Scale.R G) q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 D) q10
                             let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                             let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                             have q14 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 qi1) q11 (@Cash.Proof.aj (Scale.R G) q7 q12 q13)
                             have q15 := @Cash.Proof.cLeaf (Scale.R G) q7 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q16 := Cash.Proof.both _ _ _ _ _ _ _ q15 q10 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
                             have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ qi2 D _ _ _ (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.normAtom (Scale.R G) q7 D) (@Cash.Proof.aj _ _ _ _)) q16
                             have q18 := @Cash.Proof.aLeaf (Scale.R G) q7 q9 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                             have q19 := @Cash.Proof.aj (Scale.R G) q7 q12 (Cash.Proof.leaf ⟨0, 2, 0⟩ q9)
                             let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                             let q21 := Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 2, 0⟩ q9)
                             have q22 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q18 q19) (@Cash.Proof.aj (Scale.R G) q7 q20 q21)
                             have q23 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q14 q17 q22) (@Cash.Proof.normAtom (Scale.R G) q7 b) (@Cash.Proof.left0 _ _ q20 q21 _ _ _ (@Cash.Proof.aj _ _ q20 _)
                               (@Cash.Proof.aj _ _ _ q21))
                             let q24 := Cash.Proof.pre q4 1 Cash.Proof.eps
                             have q25 := @Cash.Proof.cLeaf (Scale.R G) q7 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 q4) q25
                             let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                             have q28 := @Cash.Proof.ajs (Scale.R G) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) q27
                             let q29 := Cash.Proof.node q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                             have q30 := Cash.Proof.left1 _ _ _ _ _ q28 (@Cash.Proof.aj (Scale.R G) q7 q20 q29)
                             let q31 := Cash.Proof.node q20 q29
                             have q32 := Cash.Proof.left0 _ _ _ _ _ q30 (@Cash.Proof.aj (Scale.R G) q7 q31 q21)
                             have q34 := fun (q5 : q8 = q3) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q23 q26 q32) q5
                             have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q7) q26 (@Cash.Proof.azl (Scale.R G) q7 q27)
                             have q38 := fun (q35 : q8 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q36 q35
                             have q39 := And.right (@Cash.Rules.max_rule (Scale.R G) q7 q3 0)
                             have q41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q7) (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
                             have q42 := @Cash.Proof.azr (Scale.R G) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                             have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 D) q41 q42
                             have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 d
                             have q45 := @Cash.Proof.cLeaf (Scale.R G) q7 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q46 := @Cash.Proof.cLeaf (Scale.R G) q7 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q47 := Cash.Proof.both _ _ _ _ _ _ _ q45 q46 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
                             have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ a b _ _ _ (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.normNeg _ _ b _ _ (@Cash.Proof.normAtom (Scale.R G) q7 b) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                               (@Cash.Proof.ajs _ _ _ _)) q47
                             have q49 := @Cash.Proof.cLeaf (Scale.R G) q7 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q50 := @Cash.Proof.cLeaf (Scale.R G) q7 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q51 := Cash.Proof.both _ _ _ _ _ _ _ q49 q50 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
                             have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 (|a - b|)) (Cash.Proof.normNeg _ _ _ q48 q51) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                             have q53 := And.right (@Cash.Rules.abs_rule (Scale.R G) q7 (a - b))
                             have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 (And.left (And.right q53))
                             have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 q2) q26 (@Cash.Proof.ajs _ _ _ q27)
                             have q56 := @Cash.Proof.cLeaf (Scale.R G) q7 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q57 := Cash.Proof.pre q2 1 Cash.Proof.eps
                             have q58 := @Cash.Proof.cLeaf (Scale.R G) q7 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q59 := Cash.Proof.both _ _ _ _ _ _ _ q56 q58 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
                             have q60 := @Cash.Proof.azl (Scale.R G) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨0, 1, 0⟩ q57))
                             have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q7) (Cash.Proof.normNeg _ _ _ q55 q59) q60
                             have q64 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub _ _ qi1 qi2 q12 q20 _ (@Cash.Proof.normAtom (Scale.R G) q7 qi1) (@Cash.Proof.normNeg _ _ qi2 _ q20 (@Cash.Proof.normAtom _ _ qi2) q15)
                               (@Cash.Proof.ajs _ _ q12 q20)) (@Cash.Proof.normAtom (Scale.R G) q7 a) (@Cash.Proof.left1 _ _ q20 q12 _ _ _ (@Cash.Proof.ajs _ _ q12 _) (@Cash.Proof.aj _ _ q20 _))
                             have q65 := @Cash.Proof.cLeaf (Scale.R G) q7 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q66 := @Cash.Proof.cLeaf (Scale.R G) q7 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q67 := Cash.Proof.both _ _ _ _ _ _ _ q46 q66 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
                             have q68 := Cash.Proof.both _ _ _ _ _ _ _ q65 q67 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
                             have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 q2) (Cash.Proof.normNeg _ _ _ q64 q68) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                             have q70 := @Cash.Rules.max_rule (Scale.R G) q7 (qi1 - qi2 + a) 0
                             have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q69 (And.left q70)
                             have q72 := @Cash.Proof.cLeaf (Scale.R G) q7 (Cash.Proof.pre |a - b| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q73 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 (|a - b|)) q72
                             let q74 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |a - b| 1 Cash.Proof.eps)
                             have q75 := @Cash.Proof.ajs (Scale.R G) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) q74
                             have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 D) q73 q75
                             have q77 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q76 eb
                             have q79 := @Cash.Proof.right0 (Scale.R G) _ q20 q74 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) Cash.Proof.z q74 q15 (@Cash.Proof.azl (Scale.R G) q7 q74)
                             have q80 := @Cash.Proof.right0 (Scale.R G) _ (Cash.Proof.node q20 q74) q29 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) q74 (Cash.Proof.node q74 q29) q79 (@Cash.Proof.aj
                               (Scale.R G) q7 q74 q29)
                             have q81 := @Cash.Proof.cLeaf (Scale.R G) q7 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                             have q83 := Cash.Proof.left1 _ _ _ _ _ q81 (@Cash.Proof.azr (Scale.R G) q7 q82)
                             let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
                             let q85 := Cash.Proof.node q13 q84
                             have q86 := Cash.Proof.both _ _ _ _ _ _ _ q83 (@Cash.Proof.ajs (Scale.R G) q7 q84 q13) (@Cash.Proof.aj (Scale.R G) q7 q82 q85)
                             have q87 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q74 q29) (Cash.Proof.node q82 q85)
                             have q89 := Cash.Proof.both _ _ _ _ _ _ _ q72 (@Cash.Proof.both _ _ _ _ q27 _ _ _ _ q25 q45 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
                             have q90 := @Cash.Proof.cLeaf (Scale.R G) q7 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q91 := @Cash.Proof.right1 (Scale.R G) _ q13 q84 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) Cash.Proof.z q13 q90 (@Cash.Proof.azr (Scale.R G) q7 q13)
                             have q92 := Cash.Proof.both _ _ _ _ _ _ _ q46 q91 (@Cash.Proof.azl (Scale.R G) q7 q13)
                             have q93 := Cash.Proof.both _ _ _ _ _ _ _ q89 q92 (@Cash.Proof.azl (Scale.R G) q7 q13)
                             have q98 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 q2) q41 (@Cash.Proof.azr (Scale.R G) q7 q84)
                             have q99 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q98 (And.left (And.right q70))
                             have q103 := fun (q1 : ¬0 ≤ q2 - q4) => have q62 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q61 (@Cash.Proof.negLE _ _ _ _ q1) :); have q63 := (Cash.Proof.hadd _ _ _ _ _ q54 q62
                               (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) :); have q96 := (fun
                               (q40 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q31 q21)) => have q78 := (Cash.Proof.hadd _ _ _ _ _ q77 q40 (@Cash.Proof.both _ _ q74 _ q31 q21 _ _ _ (@Cash.Proof.right0 _ _ q20 q29 q74 _ _
                               (@Cash.Proof.ajs _ _ q74 q20) (@Cash.Proof.aj _ _ _ q29)) (@Cash.Proof.right1 _ _ q12 _ _ q13 _ (@Cash.Proof.aLeaf _ _ q9 _ _ _ rfl) (@Cash.Proof.aj (Scale.R G) q7 q12 q13)) (@Cash.Proof.aj _ _ _ _)) :);
                               have q88 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q71 q78 (Cash.Proof.both _ _ _ _ _ _ _ q80 q86 q87) :); have q94 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q63 q88 q93 :);
                               have q95 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q44 q94 q10 :); (Cash.Proof.hfalse q95 :) :); have q101 := (fun (q97 : Cash.Proof.Holds Cash.Proof.Kind.eq q27) =>
                               have q100 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q99 (@Cash.Proof.hadd _ _ _ _ _ q27 _ q62 q97 (@Cash.Proof.left0 _ _ _ _ q27 _ _ q25 (@Cash.Proof.azl _ _ _))) q58 :); (Cash.Proof.hfalse q100 :) :);
                               (Or.elim (Or.imp q34 q38 (And.right q39)) q96 q101 :)
                             exact Classical.byContradiction q103)
                          | (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                             have q5 := fun (q1 : ¬0 ≤ 10 * S) => have q3 : ((10 * S) : (Scale.R G)) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination d + (1 / 10) * q3 + s : (0 : (Scale.R G)) < 0) :)
                             exact Classical.byContradiction q5))
  · refine (sub_le_sub_right hi _).trans ?_
    (suffices q0 : ∀ (x y : Scale.R G), |x| ≤ S → |y| ≤ S → max (x + D - (y + -D) + b) 0 ^ 2 - max (x - y + a) 0 ^ 2 ≤ 40 * S * D * 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Joint.rep_X G (A.Pt U) (A.lattice U) (A.add U) (A.smul U) (Obj.mass U) (Arena.Obj.const U) Pt.pair X Y (Pt.joint X Y)
        have q2 := @Joint.rep_Y G (A.Pt U) (A.lattice U) (A.add U) (A.smul U) (Obj.mass U) (Arena.Obj.const U) Pt.pair X Y (Pt.joint X Y)
        have q3 := Joint.stat_tail _ b (Joint.rep_shift _ D q1) (Joint.rep_shift _ (-D) q2)
        have q4 := @Joint.stat_mass G (A.Pt U) (A.lattice U) (A.add U) (A.smul U) (Obj.mass U) (Arena.Obj.const U) Pt.pair X Y (Pt.joint X Y)
        have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 38)
        have q10 := fun (q6 : Scale.R G) (q7 : Scale.R G) (q8 : |q6| ≤ S) (q9 : |q7| ≤ S) => q0 _ _ q8 q9
        have q11 := Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box G A U X Y _ X _ S q1) bx) (@Joint.last _ A U X Y (Pt.joint X Y) _ q10)
        have q12 := Joint.peel _ _ (@Iff.mp _ _ (@Joint.rep_box G A U X Y _ Y _ S q2) by') q11
        exact Joint.stat_le _ (Joint.stat_sub _ q3 (Joint.stat_tail _ a q1 q2)) (Joint.stat_mul _ (40 * S * D) q4) q12); intro _ _ _ _)
    rw [sq_sub_sq]
    clear lo hi
    rw [show 40*S*D*1 = (10*S)*(4*D) by ring]
    apply mul_le_mul <;> (first
                          | (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 qi3 qi4
                             let q2 := qi1 + D - (qi2 + -D) + b
                             let q3 := max q2 0
                             let q4 := qi1 - qi2 + a
                             let q5 := max q4 0
                             have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                             have q8 := @Scale.instIsStrictOrderedRingR G
                             let q9 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q8 }
                             let q10 := max q2 0
                             let q11 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                             have q12 := @Cash.Proof.cLeaf (Scale.R G) q9 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             let q13 := Cash.Proof.pre D 1 Cash.Proof.eps
                             have q14 := @Cash.Proof.cLeaf (Scale.R G) q9 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q15 := Cash.Proof.both _ _ _ _ _ _ _ q12 q14 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ qi2 _ _ _ _ (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.normNeg _ _ D _ _ (@Cash.Proof.normAtom _ _ D) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                               (@Cash.Proof.aj _ _ _ _)) q15
                             let q17 := Cash.Proof.pre qi1 1 Cash.Proof.eps
                             let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                             let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                             have q20 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 qi1) (@Cash.Proof.normAtom (Scale.R G) q9 D) (@Cash.Proof.aj (Scale.R G) q9 q18 q19)
                             have q21 := @Cash.Proof.aLeaf (Scale.R G) q9 q13 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q22 := Cash.Proof.leaf ⟨2, 0, 0⟩ q13
                             have q23 := Cash.Proof.left1 _ _ _ _ _ q21 (@Cash.Proof.aj (Scale.R G) q9 q18 q22)
                             let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                             have q25 := @Cash.Proof.aj (Scale.R G) q9 q24 (Cash.Proof.node q18 q22)
                             have q26 := Cash.Proof.normSub _ _ _ _ _ q20 q16 (Cash.Proof.right1 _ _ _ _ _ q23 q25)
                             have q27 := Cash.Proof.normAdd _ _ _ _ _ q26 (@Cash.Proof.normAtom (Scale.R G) q9 b) (@Cash.Proof.left1 _ _ q24 _ _ _ _ (@Cash.Proof.left0 _ _ q18 q22 _ _ _ (@Cash.Proof.ajs _ _ q18 _)
                               (@Cash.Proof.aj _ _ _ q22)) (@Cash.Proof.aj _ _ q24 _))
                             let q28 := Cash.Proof.pre q3 1 Cash.Proof.eps
                             have q29 := @Cash.Proof.cLeaf (Scale.R G) q9 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q3) q29
                             let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                             let q32 := Cash.Proof.node q24 q31
                             let q33 := Cash.Proof.pre b 1 Cash.Proof.eps
                             let q34 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) q18) q22
                             have q35 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q9 q24 q31) (@Cash.Proof.aj (Scale.R G) q9 q32 q34)
                             have q37 := fun (q7 : q10 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q27 q30 q35) q7
                             have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q9) q30 (@Cash.Proof.azl (Scale.R G) q9 q31)
                             have q41 := fun (q38 : q10 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q39 q38
                             have q42 := And.right (@Cash.Rules.max_rule (Scale.R G) q9 q2 0)
                             have q45 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub _ _ qi1 qi2 q18 q24 _ (@Cash.Proof.normAtom (Scale.R G) q9 qi1) (@Cash.Proof.normNeg _ _ qi2 _ q24 (@Cash.Proof.normAtom _ _ qi2) q12)
                               (@Cash.Proof.ajs _ _ q18 q24)) (@Cash.Proof.normAtom (Scale.R G) q9 a) (@Cash.Proof.left0 _ _ q24 q18 _ _ _ (@Cash.Proof.aj _ _ q24 _) (@Cash.Proof.aj _ _ _ q18))
                             let q46 := Cash.Proof.pre q5 1 Cash.Proof.eps
                             have q47 := @Cash.Proof.cLeaf (Scale.R G) q9 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q5) q47
                             let q49 := Cash.Proof.pre a 1 Cash.Proof.eps
                             let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
                             let q51 := Cash.Proof.node q24 q50
                             let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
                             let q53 := Cash.Proof.node q52 q51
                             have q54 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q9 q51 q52) (@Cash.Proof.aj (Scale.R G) q9 q53 q18)
                             have q56 := fun (q44 : max q4 0 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q45 q48 q54) q44
                             have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q9) q48 (@Cash.Proof.azl (Scale.R G) q9 q52)
                             have q60 := fun (q57 : max q4 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q58 q57
                             have q61 := And.right (@Cash.Rules.max_rule (Scale.R G) q9 q4 0)
                             have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 qi2) q12
                             have q64 := @Cash.Proof.cLeaf (Scale.R G) q9 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q65 := Cash.Proof.pre |qi2| 1 Cash.Proof.eps
                             have q66 := @Cash.Proof.ajs (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
                             have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|qi2|)) (Cash.Proof.normNeg _ _ _ q63 q64) q66
                             have q68 := And.right (@Cash.Rules.abs_rule (Scale.R G) q9 qi2)
                             have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 (And.left (And.right q68))
                             have q70 := @Cash.Proof.cLeaf (Scale.R G) q9 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 D) q70
                             let q72 := Cash.Proof.pre S 1 Cash.Proof.eps
                             let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
                             have q74 := @Cash.Proof.ajs (Scale.R G) q9 q73 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
                             have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 S) q71 q74
                             have q76 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q75 s
                             have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q13) rfl
                             have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q72) rfl
                             let q79 := Cash.Proof.leaf ⟨0, 2, 0⟩ q13
                             let q80 := Cash.Proof.leaf ⟨2, 0, 0⟩ q72
                             have q81 := Cash.Proof.mulL _ _ _ _ _ _ q77 q78 (@Cash.Proof.aj (Scale.R G) q9 q79 q80)
                             have q82 := Cash.Proof.hmul _ _ _ _ _ q76 (@Cash.Proof.hpos (Scale.R G) q9 (⟨2, 0, 0⟩) rfl) q81
                             have q83 := And.right (@Cash.Rules.abs_rule (Scale.R G) q9 a)
                             have q84 := @Cash.Proof.cLeaf (Scale.R G) q9 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q85 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 a) q84
                             let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |a| 1 Cash.Proof.eps)
                             have q87 := @Cash.Proof.ajs (Scale.R G) q9 q86 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
                             have q88 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|a|)) q85 q87
                             have q89 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q88 (And.left q83)
                             let q90 := Cash.Proof.pre |a - b| 1 Cash.Proof.eps
                             have q91 := @Cash.Proof.cLeaf (Scale.R G) q9 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q92 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|a - b|)) q91
                             let q93 := Cash.Proof.leaf ⟨0, 1, 0⟩ q90
                             have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 D) q92 (@Cash.Proof.ajs (Scale.R G) q9 q19 q93)
                             have q95 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q94 eb
                             have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q9 q90) rfl
                             have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q9 q13) rfl
                             have q98 := Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@Cash.Proof.aj _ _ _ _)
                             have q99 := Cash.Proof.hmul _ _ _ _ _ q95 (@Cash.Proof.hpos (Scale.R G) q9 (⟨1, 0, 1⟩) rfl) q98
                             have q100 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q89 q99 (@Cash.Proof.both _ _ _ q86 _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ q86 _) (@Cash.Proof.aj _ _ _ _))
                             have q101 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL (Scale.R G) q9 q72) rfl
                             have q102 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R G) q9 10) (@Cash.Proof.normAtom (Scale.R G) q9 S) q101
                             have q103 := @Cash.Proof.cLeaf (Scale.R G) q9 q72 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                             have q104 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd _ _ q3 q5 _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q3) (@Cash.Proof.normAtom (Scale.R G) q9 q5) (@Cash.Proof.ajs _ _ _ _))
                               (Cash.Proof.normNeg _ _ _ q102 q103) (@Cash.Proof.aj _ _ _ _)
                             have q106 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 1⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q72) rfl
                             have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q9 q46) (@Eq.refl Bool true)
                             have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q9 q28) (@Eq.refl Bool true)
                             let q109 := Cash.Proof.leaf ⟨1, 0, 1⟩ q46
                             let q110 := Cash.Proof.leaf ⟨1, 0, 1⟩ q28
                             have q111 := Cash.Proof.mulL _ _ _ _ _ _ q107 q108 (@Cash.Proof.aj (Scale.R G) q9 q109 q110)
                             let q112 := Cash.Proof.leaf ⟨0, 5, 0⟩ q72
                             have q113 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q109 q110) q112
                             have q115 := @Cash.Proof.cLeaf (Scale.R G) q9 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q116 := Cash.Proof.both _ _ _ _ _ _ _ q84 q115 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q117 := @Cash.Proof.cLeaf (Scale.R G) q9 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q118 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 b) q117
                             let q119 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
                             have q120 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 a) q118 (@Cash.Proof.aj (Scale.R G) q9 q50 q119)
                             have q121 := @Cash.Proof.cLeaf (Scale.R G) q9 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q122 := Cash.Proof.both _ _ _ _ _ _ _ q121 q117 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q123 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q120 q116) q122
                             have q124 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|a - b|)) q123 (@Cash.Proof.right0 _ _ q50 q119 _ _ _ (@Cash.Proof.aj _ _ _ q50) (@Cash.Proof.aj _ _ _ q119))
                             have q125 := And.right (@Cash.Rules.abs_rule (Scale.R G) q9 (a - b))
                             have q126 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q124 (And.left (And.right q125))
                             have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q9 q33) rfl
                             have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q9 q90) rfl
                             have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q9 q49) rfl
                             have q130 := Cash.Proof.mulL _ _ _ _ _ _ q128 q129 (@Cash.Proof.aj _ _ _ _)
                             let q131 := Cash.Proof.leaf ⟨1, 0, 1⟩ q90
                             let q132 := Cash.Proof.leaf ⟨1, 0, 1⟩ q49
                             let q133 := Cash.Proof.leaf ⟨0, 1, 1⟩ q33
                             have q134 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q131 q132) q133
                             have q135 := Cash.Proof.hmul _ _ _ _ _ q126 (@Cash.Proof.hpos (Scale.R G) q9 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q130 q127 q134)
                             let q136 := Cash.Proof.node q110 q132
                             have q137 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q9 q110 q132) (@Cash.Proof.aj (Scale.R G) q9 q131 q136)
                             let q138 := Cash.Proof.node q131 q136
                             have q139 := Cash.Proof.left1 _ _ _ _ _ q137 (@Cash.Proof.aj (Scale.R G) q9 q109 q138)
                             have q140 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q109 q138) (Cash.Proof.node q133 q112)
                             have q141 := Cash.Proof.both _ _ _ _ _ _ _ q139 (@Cash.Proof.ajs (Scale.R G) q9 q112 q133) q140
                             have q143 := @Cash.Proof.cLeaf (Scale.R G) q9 q90 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                             have q144 := @Cash.Proof.aLeaf (Scale.R G) q9 q49 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                             have q145 := @Cash.Proof.aj (Scale.R G) q9 q110 (Cash.Proof.leaf ⟨0, 1, 1⟩ q49)
                             let q146 := Cash.Proof.node q110 (Cash.Proof.leaf ⟨0, 1, 1⟩ q49)
                             have q147 := @Cash.Proof.right1 (Scale.R G) _ q110 q132 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49) (Cash.Proof.leaf ⟨0, 1, 1⟩ q49) q146 q144 q145
                             have q148 := Cash.Proof.both _ _ _ _ _ _ _ q143 q147 (@Cash.Proof.azl (Scale.R G) q9 q146)
                             have q149 := Cash.Proof.right1 _ _ _ _ _ q148 (@Cash.Proof.aj (Scale.R G) q9 q109 q146)
                             have q150 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 1⟩ q13) q112
                             have q151 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q9 q86 q133) q150 (@Cash.Proof.aj _ _ _ _)
                             let q152 := Cash.Proof.node q109 q146
                             let q153 := Cash.Proof.node q133 q86
                             have q154 := @Cash.Proof.aj (Scale.R G) q9 q152 (Cash.Proof.node q153 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q13) q112))
                             have q156 := @Cash.Proof.aLeaf (Scale.R G) q9 q13 (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                             have q157 := @Cash.Proof.aLeaf (Scale.R G) q9 q72 (⟨2, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 3, 0⟩) rfl
                             have q158 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨0, 3, 1⟩ q13) (Cash.Proof.leaf ⟨0, 3, 0⟩ q72)
                             let q159 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3, 1⟩ q13) (Cash.Proof.leaf ⟨0, 3, 0⟩ q72)
                             have q160 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q156 q157 q158) (@Cash.Proof.aj (Scale.R G) q9 q153 q159)
                             have q161 := @Cash.Proof.aj (Scale.R G) q9 q152 (Cash.Proof.node q153 q159)
                             have q163 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q9) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q164 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 D) q163 (@Cash.Proof.azr (Scale.R G) q9 q19)
                             have q165 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q164 d
                             have q166 := Cash.Proof.hmul _ _ _ _ _ q165 (@Cash.Proof.hpos (Scale.R G) q9 (⟨1, 0, 1⟩) rfl) q97
                             have q167 := @Cash.Proof.cLeaf (Scale.R G) q9 (Cash.Proof.pre |a| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q168 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|a|)) q167
                             let q169 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |a| 1 Cash.Proof.eps)
                             have q170 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 S) q168 (@Cash.Proof.ajs (Scale.R G) q9 q73 q169)
                             have q171 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q170 al
                             have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q9 q46) rfl
                             have q173 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q9 q11) rfl
                             let q174 := Cash.Proof.leaf ⟨0, 1, 1⟩ q11
                             have q175 := Cash.Proof.mulL _ _ _ _ _ _ q173 q129 (@Cash.Proof.aj (Scale.R G) q9 q174 q132)
                             let q176 := Cash.Proof.leaf ⟨0, 1, 1⟩ q46
                             have q177 := @Cash.Proof.aj (Scale.R G) q9 q176 (Cash.Proof.node q174 q132)
                             have q178 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q9 q17) rfl
                             have q179 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q172 q175 q177) q178 (@Cash.Proof.aj _ _ _ _)
                             have q182 := And.right (@Cash.Rules.abs_rule (Scale.R G) q9 qi1)
                             have q183 := @Cash.Proof.cLeaf (Scale.R G) q9 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q184 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 qi1) q183
                             let q185 := Cash.Proof.pre |qi1| 1 Cash.Proof.eps
                             have q186 := @Cash.Proof.ajs (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q185) (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                             have q187 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|qi1|)) q184 q186
                             have q188 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q187 (And.left q182)
                             have q189 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Scale.R G) q9 q28) rfl
                             let q190 := Cash.Proof.leaf ⟨0, 1, 1⟩ q28
                             have q191 := Cash.Proof.mulL _ _ _ _ _ _ q173 q189 (@Cash.Proof.aj (Scale.R G) q9 q174 q190)
                             have q192 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q13) rfl
                             have q193 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Scale.R G) q9 q33) rfl
                             let q194 := Cash.Proof.leaf ⟨1, 0, 1⟩ q33
                             have q195 := @Cash.Proof.aj (Scale.R G) q9 q194 (Cash.Proof.leaf ⟨1, 0, 1⟩ q17)
                             let q196 := Cash.Proof.node q194 (Cash.Proof.leaf ⟨1, 0, 1⟩ q17)
                             have q197 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q193 q178 q195) q192 (@Cash.Proof.aj (Scale.R G) q9 q196 q19)
                             let q198 := Cash.Proof.node q174 q190
                             have q199 := @Cash.Proof.aj (Scale.R G) q9 q198 (Cash.Proof.node q196 q19)
                             have q201 := @Cash.Proof.cLeaf (Scale.R G) q9 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q202 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|qi2|)) q201
                             let q203 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
                             have q204 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 S) q202 (@Cash.Proof.aj (Scale.R G) q9 q73 q203)
                             have q205 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q204 qi4
                             have q206 := @Cash.Proof.cLeaf (Scale.R G) q9 q185 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q207 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|qi1|)) q206
                             have q208 := @Cash.Proof.aj (Scale.R G) q9 q73 (Cash.Proof.leaf ⟨0, 1, 0⟩ q185)
                             have q209 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 S) q207 q208
                             have q210 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q209 qi3
                             have q211 := @Cash.Proof.aLeaf (Scale.R G) q9 q72 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q212 := @Cash.Proof.aj (Scale.R G) q9 q203 (Cash.Proof.leaf ⟨0, 1, 0⟩ q185)
                             have q213 := Cash.Proof.both _ _ _ _ _ _ _ q211 q212 (@Cash.Proof.aj _ _ q80 _)
                             have q215 := Cash.Proof.right1 _ _ _ _ _ q206 (@Cash.Proof.azr (Scale.R G) q9 q203)
                             have q216 := Cash.Proof.right1 _ _ _ _ _ q215 (@Cash.Proof.aj (Scale.R G) q9 q80 q203)
                             let q217 := Cash.Proof.node q80 q203
                             have q218 := Cash.Proof.right1 _ _ _ _ _ q216 (@Cash.Proof.aj (Scale.R G) q9 q19 q217)
                             have q219 := @Cash.Proof.aLeaf (Scale.R G) q9 q17 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                             have q220 := @Cash.Proof.aj (Scale.R G) q9 q194 (Cash.Proof.leaf ⟨0, 1, 1⟩ q17)
                             let q221 := Cash.Proof.node q194 (Cash.Proof.leaf ⟨0, 1, 1⟩ q17)
                             let q222 := Cash.Proof.node q19 q217
                             have q223 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q219 q220) q218 (@Cash.Proof.aj (Scale.R G) q9 q221 q222)
                             have q224 := @Cash.Proof.aj (Scale.R G) q9 q198 (Cash.Proof.node q221 q222)
                             have q226 := @Cash.Proof.cLeaf (Scale.R G) q9 q17 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                             have q227 := Cash.Proof.left1 _ _ _ _ _ q226 (@Cash.Proof.azr (Scale.R G) q9 q169)
                             have q228 := Cash.Proof.right1 _ _ _ _ _ q227 (@Cash.Proof.aj (Scale.R G) q9 q194 q169)
                             have q229 := @Cash.Proof.aLeaf (Scale.R G) q9 q13 (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) rfl
                             have q230 := @Cash.Proof.aLeaf (Scale.R G) q9 q72 (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                             have q231 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨3, 0, 0⟩ q72) q203
                             let q232 := Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ q72) q203
                             have q233 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨3, 0, 1⟩ q13) q232
                             have q234 := Cash.Proof.both _ _ _ _ _ _ _ q229 (Cash.Proof.right0 _ _ _ _ _ q230 q231) q233
                             let q235 := Cash.Proof.node q194 q169
                             let q236 := Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 1⟩ q13) q232
                             have q237 := Cash.Proof.both _ _ _ _ _ _ _ q228 q234 (@Cash.Proof.aj (Scale.R G) q9 q235 q236)
                             have q238 := @Cash.Proof.aLeaf (Scale.R G) q9 q11 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                             let q239 := Cash.Proof.node q190 q132
                             have q240 := Cash.Proof.both _ _ _ _ _ _ _ q238 (@Cash.Proof.ajs (Scale.R G) q9 q132 q190) (@Cash.Proof.aj (Scale.R G) q9 q24 q239)
                             let q241 := Cash.Proof.node q24 q239
                             have q242 := Cash.Proof.left1 _ _ _ _ _ q240 (@Cash.Proof.aj (Scale.R G) q9 q176 q241)
                             have q243 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q176 q241) (Cash.Proof.node q235 q236)
                             have q245 := @Cash.Proof.cLeaf (Scale.R G) q9 q46 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                             have q246 := @Cash.Proof.cLeaf (Scale.R G) q9 q28 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                             have q247 := @Cash.Proof.cLeaf (Scale.R G) q9 q49 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                             have q248 := @Cash.Proof.both (Scale.R G) _ q110 (Cash.Proof.leaf ⟨0, 1, 1⟩ q49) q190 q132 Cash.Proof.z Cash.Proof.z Cash.Proof.z q246 q247 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q249 := @Cash.Proof.right1 (Scale.R G) _ q24 q239 q146 Cash.Proof.z q24 q248 (@Cash.Proof.azr (Scale.R G) q9 q24)
                             have q250 := @Cash.Proof.both (Scale.R G) _ q109 q146 q176 q241 Cash.Proof.z q24 q24 q245 q249 (@Cash.Proof.azl (Scale.R G) q9 q24)
                             have q251 := @Cash.Proof.cLeaf (Scale.R G) q9 q33 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                             have q252 := Cash.Proof.both _ _ _ _ _ _ _ q251 q167 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q253 := @Cash.Proof.cLeaf (Scale.R G) q9 q13 (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
                             have q254 := @Cash.Proof.cLeaf (Scale.R G) q9 q72 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                             have q255 := Cash.Proof.right0 _ _ _ _ _ q254 (@Cash.Proof.azl (Scale.R G) q9 q203)
                             have q256 := Cash.Proof.both _ _ _ _ _ _ _ q253 q255 (@Cash.Proof.azl (Scale.R G) q9 q203)
                             have q257 := @Cash.Proof.both (Scale.R G) _ q153 q159 q235 q236 Cash.Proof.z q203 q203 q252 q256 (@Cash.Proof.azl (Scale.R G) q9 q203)
                             have q258 := Cash.Proof.both _ _ _ _ _ _ _ q250 q257 (@Cash.Proof.aj (Scale.R G) q9 q24 q203)
                             have q260 := Cash.Proof.both _ _ _ _ _ _ _ q12 q201 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q264 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 6⟩) (⟨0, 1, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q33) rfl
                             have q265 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q90) rfl
                             have q266 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q49) rfl
                             have q267 := Cash.Proof.mulL _ _ _ _ _ _ q265 q266 (@Cash.Proof.aj _ _ _ _)
                             let q268 := Cash.Proof.leaf ⟨1, 0, 6⟩ q90
                             let q269 := Cash.Proof.leaf ⟨0, 1, 6⟩ q33
                             have q270 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q268 (Cash.Proof.leaf ⟨1, 0, 6⟩ q49)) q269
                             have q271 := Cash.Proof.hmul _ _ _ _ _ q126 (@Cash.Proof.hpos (Scale.R G) q9 (⟨1, 0, 6⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q267 q264 q270)
                             have q272 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 6⟩) (⟨0, 10, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q72) rfl
                             have q273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q46) rfl
                             have q274 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q28) rfl
                             let q275 := Cash.Proof.leaf ⟨1, 0, 6⟩ q46
                             let q276 := Cash.Proof.leaf ⟨1, 0, 6⟩ q28
                             have q277 := Cash.Proof.mulL _ _ _ _ _ _ q273 q274 (@Cash.Proof.aj (Scale.R G) q9 q275 q276)
                             let q278 := Cash.Proof.leaf ⟨0, 10, 6⟩ q72
                             have q279 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q275 q276) q278
                             have q281 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q5) (@Cash.Proof.normNeg _ _ q4 _ _ q45 (@Cash.Proof.both _ _ q51 q18 _ _ _ _ _ (@Cash.Proof.both _ _ q24 q50 _ _ _ _ _ q64 q84
                               (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) q183 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z))) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                             have q282 := And.left (@Cash.Rules.max_rule (Scale.R G) q9 q4 0)
                             have q283 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q281 q282
                             have q284 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 6⟩) (⟨0, 1, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q17) rfl
                             have q285 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q11) rfl
                             have q286 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 6⟩) (⟨0, 1, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q49) rfl
                             let q287 := Cash.Proof.leaf ⟨1, 0, 6⟩ q11
                             let q288 := Cash.Proof.leaf ⟨0, 1, 6⟩ q49
                             have q289 := Cash.Proof.mulL _ _ _ _ _ _ q285 q286 (@Cash.Proof.aj (Scale.R G) q9 q287 q288)
                             let q290 := Cash.Proof.node q287 q288
                             have q291 := Cash.Proof.mulL _ _ _ _ _ _ q273 q289 (@Cash.Proof.aj (Scale.R G) q9 q275 q290)
                             let q292 := Cash.Proof.leaf ⟨0, 1, 6⟩ q17
                             have q293 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q275 q290) q292
                             have q294 := Cash.Proof.hmul _ _ _ _ _ q283 (@Cash.Proof.hpos (Scale.R G) q9 (⟨1, 0, 6⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q291 q284 q293)
                             have q295 := @Cash.Proof.aLeaf (Scale.R G) q9 q46 (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (⟨2, 0, 6⟩) rfl
                             let q296 := Cash.Proof.node q276 q288
                             have q297 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q9 q276 q288) (@Cash.Proof.aj (Scale.R G) q9 q287 q296)
                             let q298 := Cash.Proof.leaf ⟨2, 0, 6⟩ q46
                             let q299 := Cash.Proof.node q287 q296
                             have q300 := Cash.Proof.both _ _ _ _ _ _ _ q295 q297 (@Cash.Proof.aj (Scale.R G) q9 q298 q299)
                             have q301 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q298 q299) (Cash.Proof.node q292 q278)
                             have q302 := Cash.Proof.both _ _ _ _ _ _ _ q300 (@Cash.Proof.ajs (Scale.R G) q9 q278 q292) q301
                             have q304 := @Cash.Proof.cLeaf (Scale.R G) q9 q49 (⟨1, 0, 6⟩) (⟨0, 1, 6⟩) rfl
                             have q305 := @Cash.Proof.right1 (Scale.R G) _ q276 q288 (Cash.Proof.leaf ⟨1, 0, 6⟩ q49) Cash.Proof.z q276 q304 (@Cash.Proof.azr (Scale.R G) q9 q276)
                             let q306 := Cash.Proof.node q287 q268
                             have q307 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q9 q268 q287) q305 (@Cash.Proof.aj (Scale.R G) q9 q306 q276)
                             let q308 := Cash.Proof.node q306 q276
                             have q309 := Cash.Proof.right1 _ _ _ _ _ q307 (@Cash.Proof.aj (Scale.R G) q9 q298 q308)
                             let q310 := Cash.Proof.node q269 q292
                             have q311 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q9 q269 q292) (@Cash.Proof.aj (Scale.R G) q9 q310 q278)
                             let q312 := Cash.Proof.node q298 q308
                             have q313 := @Cash.Proof.aj (Scale.R G) q9 q312 (Cash.Proof.node q310 q278)
                             have q315 := @Cash.Proof.cLeaf (Scale.R G) q9 q72 (⟨10, 0, 6⟩) (⟨0, 10, 6⟩) rfl
                             let q316 := Cash.Proof.leaf ⟨0, 10, 6⟩ q13
                             have q317 := Cash.Proof.left1 _ _ _ _ _ q315 (@Cash.Proof.azr (Scale.R G) q9 q316)
                             have q318 := @Cash.Proof.right1 (Scale.R G) _ q310 q278 (Cash.Proof.node q316 (Cash.Proof.leaf ⟨10, 0, 6⟩ q72)) q316 (Cash.Proof.node q310 q316) q317 (@Cash.Proof.aj (Scale.R G) q9 q310 q316)
                             have q319 := @Cash.Proof.aj (Scale.R G) q9 q312 (Cash.Proof.node q310 q316)
                             have q320 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 6⟩) (⟨0, 10, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q13) rfl
                             have q321 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 6⟩) (⟨10, 0, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q72) rfl
                             have q322 := @Cash.Proof.aj (Scale.R G) q9 q316 (Cash.Proof.leaf ⟨10, 0, 6⟩ q72)
                             have q323 := Cash.Proof.hmul _ _ _ _ _ q76 (@Cash.Proof.hpos (Scale.R G) q9 (⟨10, 0, 6⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q320 q321 q322)
                             have q325 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 6⟩) (⟨0, 1, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q11) rfl
                             have q326 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 6⟩) (⟨0, 1, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q28) rfl
                             let q327 := Cash.Proof.leaf ⟨0, 1, 6⟩ q11
                             let q328 := Cash.Proof.leaf ⟨0, 1, 6⟩ q28
                             have q329 := Cash.Proof.mulL _ _ _ _ _ _ q325 q326 (@Cash.Proof.aj (Scale.R G) q9 q327 q328)
                             have q330 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 6⟩) (⟨2, 0, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q13) rfl
                             have q331 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q33) rfl
                             have q332 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q17) rfl
                             have q333 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 6⟩ q33) (Cash.Proof.leaf ⟨1, 0, 6⟩ q17)
                             let q334 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 6⟩ q33) (Cash.Proof.leaf ⟨1, 0, 6⟩ q17)
                             have q335 := @Cash.Proof.aj (Scale.R G) q9 q334 (Cash.Proof.leaf ⟨2, 0, 6⟩ q13)
                             have q336 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q331 q332 q333) q330 q335
                             have q337 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q327 q328) (Cash.Proof.node q334 (Cash.Proof.leaf ⟨2, 0, 6⟩ q13))
                             have q339 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 6⟩) (⟨0, 1, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q90) rfl
                             have q340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 6⟩) (⟨1, 0, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q13) rfl
                             have q341 := Cash.Proof.mulL _ _ _ _ _ _ q339 q340 (@Cash.Proof.aj _ _ _ _)
                             have q342 := Cash.Proof.hmul _ _ _ _ _ q95 (@Cash.Proof.hpos (Scale.R G) q9 (⟨1, 0, 6⟩) rfl) q341
                             have q343 := @Cash.Proof.ajs (Scale.R G) q9 (Cash.Proof.leaf ⟨0, 1, 6⟩ q90) q327
                             let q344 := Cash.Proof.node q327 (Cash.Proof.leaf ⟨0, 1, 6⟩ q90)
                             have q345 := Cash.Proof.right0 _ _ _ _ _ q343 (@Cash.Proof.aj (Scale.R G) q9 q344 q328)
                             have q346 := @Cash.Proof.aLeaf (Scale.R G) q9 q13 (⟨1, 0, 6⟩) (⟨2, 0, 6⟩) (⟨3, 0, 6⟩) rfl
                             have q347 := @Cash.Proof.aj (Scale.R G) q9 q334 (Cash.Proof.leaf ⟨3, 0, 6⟩ q13)
                             let q348 := Cash.Proof.node q334 (Cash.Proof.leaf ⟨3, 0, 6⟩ q13)
                             have q349 := @Cash.Proof.right1 (Scale.R G) _ q334 (Cash.Proof.leaf ⟨2, 0, 6⟩ q13) (Cash.Proof.leaf ⟨1, 0, 6⟩ q13) (Cash.Proof.leaf ⟨3, 0, 6⟩ q13) q348 q346 q347
                             let q350 := Cash.Proof.node q344 q328
                             have q351 := Cash.Proof.both _ _ _ _ _ _ _ q345 q349 (@Cash.Proof.aj (Scale.R G) q9 q350 q348)
                             have q353 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 6⟩) (⟨0, 2, 6⟩) (@Cash.Proof.epsR (Scale.R G) q9 q46) rfl
                             let q354 := Cash.Proof.leaf ⟨0, 2, 6⟩ q46
                             have q356 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q354 q350) q348
                             have q357 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q9 q354 q350) q356
                             have q359 := @Cash.Proof.cLeaf (Scale.R G) q9 q46 (⟨2, 0, 6⟩) (⟨0, 2, 6⟩) rfl
                             have q360 := @Cash.Proof.cLeaf (Scale.R G) q9 q28 (⟨1, 0, 6⟩) (⟨0, 1, 6⟩) rfl
                             have q361 := @Cash.Proof.cLeaf (Scale.R G) q9 q11 (⟨1, 0, 6⟩) (⟨0, 1, 6⟩) rfl
                             have q362 := @Cash.Proof.cLeaf (Scale.R G) q9 q90 (⟨1, 0, 6⟩) (⟨0, 1, 6⟩) rfl
                             have q363 := Cash.Proof.both _ _ _ _ _ _ _ q361 q362 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q364 := Cash.Proof.both _ _ _ _ _ _ _ q363 q360 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q365 := @Cash.Proof.both (Scale.R G) _ q298 q308 q354 q350 Cash.Proof.z Cash.Proof.z Cash.Proof.z q359 q364 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q366 := @Cash.Proof.cLeaf (Scale.R G) q9 q33 (⟨0, 1, 6⟩) (⟨1, 0, 6⟩) rfl
                             have q367 := @Cash.Proof.cLeaf (Scale.R G) q9 q17 (⟨0, 1, 6⟩) (⟨1, 0, 6⟩) rfl
                             have q368 := Cash.Proof.both _ _ _ _ _ _ _ q366 q367 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q369 := @Cash.Proof.aLeaf (Scale.R G) q9 q13 (⟨0, 10, 6⟩) (⟨3, 0, 6⟩) (⟨0, 1, 0⟩) rfl
                             have q370 := @Cash.Proof.azl (Scale.R G) q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
                             have q371 := @Cash.Proof.both (Scale.R G) _ q312 (Cash.Proof.node q310 q316) (Cash.Proof.node q354 q350) q348 Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) q365
                               (Cash.Proof.both _ _ _ _ _ _ _ q368 q369 q370) q370
                             have q378 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (|a - b|)) (Cash.Proof.normNeg _ _ _ q120 q116) (@Cash.Proof.right0 _ _ _ _ _ _ _
                               (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))) (And.left q125)
                             have q379 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 0⟩) (⟨11, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q13) rfl
                             have q380 := Cash.Proof.hmul _ _ _ _ _ q165 (@Cash.Proof.hpos (Scale.R G) q9 (⟨11, 0, 0⟩) rfl) q379
                             have q382 := @Cash.Proof.aLeaf (Scale.R G) q9 q13 (⟨11, 0, 0⟩) (⟨1, 0, 0⟩) (⟨12, 0, 0⟩) rfl
                             have q383 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨12, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 10, 0⟩ q72)
                             let q384 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                             let q385 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                             have q386 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q384 (Cash.Proof.node q93 q385)) (Cash.Proof.node (Cash.Proof.leaf ⟨12, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 10, 0⟩ q72))
                             have q387 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q382 q383) q386
                             have q389 := Cash.Proof.both _ _ _ _ _ _ _ q117 q183 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q390 := @Cash.Proof.cLeaf (Scale.R G) q9 q13 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                             have q391 := Cash.Proof.both _ _ _ _ _ _ _ q389 q390 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q392 := Cash.Proof.both _ _ _ _ _ _ _ q64 q391 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q393 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q3) (Cash.Proof.normNeg _ _ _ q27 q392) (@Cash.Proof.right0 _ _ _ _ q385 _ _ (@Cash.Proof.ajs _ _ q385 _) (@Cash.Proof.aj _ _ _ _))
                             have q394 := And.left (@Cash.Rules.max_rule (Scale.R G) q9 q2 0)
                             have q395 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q393 q394
                             have q397 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q13) rfl
                             have q398 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q72) rfl
                             let q399 := Cash.Proof.leaf ⟨10, 0, 0⟩ q72
                             have q400 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨0, 10, 0⟩ q13) q399
                             have q401 := Cash.Proof.hmul _ _ _ _ _ q76 (@Cash.Proof.hpos (Scale.R G) q9 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q397 q398 q400)
                             let q402 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 10, 0⟩ q13) q399
                             have q404 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q13) rfl
                             have q405 := Cash.Proof.hmul _ _ _ _ _ q165 (@Cash.Proof.hpos (Scale.R G) q9 (⟨10, 0, 0⟩) rfl) q404
                             have q407 := @Cash.Proof.left1 (Scale.R G) _ q384 q385 q31 Cash.Proof.z q384 q29 (@Cash.Proof.azr (Scale.R G) q9 q384)
                             have q408 := @Cash.Proof.cLeaf (Scale.R G) q9 q13 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                             have q409 := @Cash.Proof.cLeaf (Scale.R G) q9 q72 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                             have q410 := Cash.Proof.both _ _ _ _ _ _ _ q408 q409 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q411 := @Cash.Proof.both (Scale.R G) _ (Cash.Proof.node q384 q385) (Cash.Proof.node (Cash.Proof.leaf ⟨10, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 10, 0⟩ q72)) q31 q402 q384 Cash.Proof.z q384 q407 q410
                               (@Cash.Proof.azr (Scale.R G) q9 q384)
                             have q413 := @Cash.Proof.cLeaf (Scale.R G) q9 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q417 := Cash.Proof.node q385 q50
                             have q418 := Cash.Proof.both _ _ _ _ _ _ _ q12 (@Cash.Proof.aj (Scale.R G) q9 q385 q50) (@Cash.Proof.azl (Scale.R G) q9 q417)
                             have q419 := Cash.Proof.right1 _ _ _ _ _ q418 (@Cash.Proof.aj (Scale.R G) q9 q52 q417)
                             have q420 := @Cash.Proof.cLeaf (Scale.R G) q9 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q421 := Cash.Proof.left1 _ _ _ _ _ q420 (@Cash.Proof.azr (Scale.R G) q9 q119)
                             have q422 := Cash.Proof.left0 _ _ _ _ _ q421 (@Cash.Proof.aj (Scale.R G) q9 q119 q79)
                             have q423 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q52 q417) (Cash.Proof.node q119 q79)
                             have q425 := @Cash.Proof.aLeaf (Scale.R G) q9 q28 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                             let q426 := Cash.Proof.node q31 q50
                             have q427 := @Cash.Proof.left0 (Scale.R G) _ q385 q50 (Cash.Proof.leaf ⟨0, 2, 0⟩ q28) q31 q426 q425 (@Cash.Proof.aj (Scale.R G) q9 q31 q50)
                             have q428 := Cash.Proof.left1 _ _ _ _ _ q427 (@Cash.Proof.aj (Scale.R G) q9 q52 q426)
                             have q429 := @Cash.Proof.aLeaf (Scale.R G) q9 q13 (⟨0, 2, 0⟩) (⟨0, 10, 0⟩) (⟨0, 12, 0⟩) rfl
                             have q430 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨0, 12, 0⟩ q13) q399
                             let q431 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 12, 0⟩ q13) q399
                             have q432 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q429 q430) (@Cash.Proof.aj (Scale.R G) q9 q119 q431)
                             have q433 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q52 q426) (Cash.Proof.node q119 q431)
                             have q434 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q28) rfl
                             have q436 := @Cash.Proof.ajs (Scale.R G) q9 q402 (Cash.Proof.leaf ⟨0, 2, 0⟩ q28)
                             have q439 := Cash.Proof.right0 _ _ _ _ _ q29 (@Cash.Proof.azl (Scale.R G) q9 q50)
                             let q440 := Cash.Proof.node q93 q50
                             have q441 := @Cash.Proof.left1 (Scale.R G) _ q93 q385 q426 q50 q440 q439 (@Cash.Proof.aj (Scale.R G) q9 q93 q50)
                             have q442 := Cash.Proof.both _ _ _ _ _ _ _ q47 q441 (@Cash.Proof.azl (Scale.R G) q9 q440)
                             have q443 := @Cash.Proof.cLeaf (Scale.R G) q9 q13 (⟨12, 0, 0⟩) (⟨0, 12, 0⟩) rfl
                             have q444 := Cash.Proof.both _ _ _ _ _ _ _ q443 q409 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
                             have q445 := Cash.Proof.right1 _ _ _ _ _ q444 (@Cash.Proof.azr (Scale.R G) q9 q119)
                             have q446 := Cash.Proof.both _ _ _ _ _ _ _ q442 q445 (@Cash.Proof.aj (Scale.R G) q9 q440 q119)
                             have q451 := fun (q1 : ¬q3 + q5 ≤ 10 * S) => have q105 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q104 (@Cash.Proof.negLE _ _ _ _ q1) :); have q114 := (Cash.Proof.hmul _ _ _ _ _ q105 (@Cash.Proof.hpos
                               (Scale.R G) q9 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q111 q106 q113) :); have q142 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q114 q135 q141 :);
                               have q155 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q100 q142 (Cash.Proof.both _ _ _ _ _ _ _ q149 q151 q154) :);
                               have q162 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q82 q155 (Cash.Proof.right1 _ _ _ _ _ q160 q161) :); have q280 := (Cash.Proof.hmul _ _ _ _ _ q105 (@Cash.Proof.hpos (Scale.R G) q9
                               (⟨1, 0, 6⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q277 q272 q279) :); have q303 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q280 q294 q302 :);
                               have q314 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q271 q303 (Cash.Proof.both _ _ _ _ _ _ _ q309 q311 q313) :);
                               have q324 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q323 q314 (Cash.Proof.right1 _ _ _ _ _ q318 q319) :); have q376 := (fun (q43 : Cash.Proof.Holds Cash.Proof.Kind.eq
                               (Cash.Proof.node q32 q34)) => have q200 := (Cash.Proof.heqMul _ _ _ q43 (Cash.Proof.mulL _ _ _ _ _ _ q191 q197 q199) :); have q214 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q200
                               (Cash.Proof.hadd _ _ _ _ _ q205 q210 q213) (@Cash.Proof.left1 _ _ q198 _ _ _ _ (@Cash.Proof.left1 _ _ q196 q19 _ _ _ (@Cash.Proof.aj _ _ q19 _) (@Cash.Proof.aj _ _ q196 _)) (@Cash.Proof.aj _ _ q198 _)) :);
                               have q225 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q188 q214 (Cash.Proof.right1 _ _ _ _ _ q223 q224) :); have q262 := (fun (q62 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q53 q18)) =>
                               have q180 := (Cash.Proof.hadd _ _ _ _ _ q171 (Cash.Proof.heqMul _ _ _ q62 q179) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ q169 q73 _ _ _ (@Cash.Proof.aj _ _ q169 _) (@Cash.Proof.aj _ _ _ q73))
                               (@Cash.Proof.aj _ _ _ _)) :); have q181 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q166 q180 (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ _ q73 _ _ _
                               (@Cash.Proof.aj _ _ _ q73) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q244 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q181 q225
                               (Cash.Proof.both _ _ _ _ _ _ _ q242 q237 q243) :); have q259 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q162 q244 q258 :);
                               have q261 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q69 q259 q260 :); (Cash.Proof.hfalse q261 :) :); have q338 := (Cash.Proof.heqMul _ _ _ q43 (Cash.Proof.mulL _ _ _ _ _ _ q329 q336 q337) :);
                               have q352 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q342 q338 q351 :); have q374 := (fun (q263 : Cash.Proof.Holds Cash.Proof.Kind.eq q52) => have q355 := (@Cash.Proof.heqMul (Scale.R G) _ q52
                               (Cash.Proof.leaf ⟨2, 0, 6⟩ Cash.Proof.eps) q354 q263 q353 :); have q358 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q355 q352 q357 :);
                               have q372 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q324 q358 q371 :); have q373 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q165 q372 q70 :); (Cash.Proof.hfalse q373 :) :); (Or.elim
                               (Or.imp q56 q60 (And.right q61)) q262 q374 :) :); have q381 := (Cash.Proof.hadd _ _ _ _ _ q95 q105 (@Cash.Proof.both _ _ q93 q19 _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ q93 _ _ (@Cash.Proof.aj _ _ q93 _)
                               (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ q19 _) (@Cash.Proof.aj _ _ _ _)) :); have q388 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q380 q381 q387 :);
                               have q406 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q405 q105 (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) :); have q449 := (fun
                               (q377 : Cash.Proof.Holds Cash.Proof.Kind.eq q31) => have q403 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q401 q377 (@Cash.Proof.ajs (Scale.R G) q9 q402 q31) :);
                               have q412 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q406 q403 q411 :); have q415 := (fun (q396 : Cash.Proof.Holds Cash.Proof.Kind.eq q52) =>
                               have q414 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q396 q412 q413 :); (Cash.Proof.hfalse q414 :) :); have q416 := (Or.resolve_right (Or.imp q56 q60 (And.right q61)) q415 :);
                               have q424 := (Cash.Proof.hadd _ _ _ _ _ q395 q416 (Cash.Proof.both _ _ _ _ _ _ _ q419 q422 q423) :); have q435 := (@Cash.Proof.heqMul (Scale.R G) _ q31 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                               (Cash.Proof.leaf ⟨0, 2, 0⟩ q28) q377 q434 :); have q437 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q401 q435 q436 :); have q438 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q424 q437
                               (Cash.Proof.both _ _ _ _ _ _ _ q428 q432 q433) :); have q447 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q388 q438 q446 :);
                               have q448 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q378 q447 (@Cash.Proof.both _ _ _ _ q440 q119 _ _ _ (@Cash.Proof.both _ _ _ _ q93 q50 _ _ _ q91 q121 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) q117
                               (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q448 :) :); (Or.elim (Or.imp q37 q41 (And.right q42)) q376 q449 :)
                             exact Classical.byContradiction q451)
                          | (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 _ _
                             let q2 := qi1 + D - (qi2 + -D) + b
                             let q3 := max q2 0
                             let q4 := max (qi1 - qi2 + a) 0
                             have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                             have q7 := @Scale.instIsStrictOrderedRingR G
                             let q8 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q7 }
                             let q9 := max q2 0
                             let q10 := Cash.Proof.pre qi2 1 Cash.Proof.eps
                             have q11 := @Cash.Proof.cLeaf (Scale.R G) q8 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             let q12 := Cash.Proof.pre D 1 Cash.Proof.eps
                             have q13 := @Cash.Proof.cLeaf (Scale.R G) q8 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q14 := Cash.Proof.both _ _ _ _ _ _ _ q11 q13 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
                             have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ qi2 _ _ _ _ (@Cash.Proof.normAtom _ _ qi2) (@Cash.Proof.normNeg _ _ D _ _ (@Cash.Proof.normAtom _ _ D) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                               (@Cash.Proof.aj _ _ _ _)) q14
                             let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                             let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                             have q18 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 qi1) (@Cash.Proof.normAtom (Scale.R G) q8 D) (@Cash.Proof.aj (Scale.R G) q8 q16 q17)
                             have q19 := @Cash.Proof.aLeaf (Scale.R G) q8 q12 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q20 := Cash.Proof.leaf ⟨2, 0, 0⟩ q12
                             have q21 := Cash.Proof.left1 _ _ _ _ _ q19 (@Cash.Proof.aj (Scale.R G) q8 q16 q20)
                             let q22 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                             have q23 := @Cash.Proof.aj (Scale.R G) q8 q22 (Cash.Proof.node q16 q20)
                             have q24 := Cash.Proof.normSub _ _ _ _ _ q18 q15 (Cash.Proof.right1 _ _ _ _ _ q21 q23)
                             have q25 := Cash.Proof.normAdd _ _ _ _ _ q24 (@Cash.Proof.normAtom (Scale.R G) q8 b) (@Cash.Proof.left1 _ _ q22 _ _ _ _ (@Cash.Proof.left0 _ _ q16 q20 _ _ _ (@Cash.Proof.ajs _ _ q16 _)
                               (@Cash.Proof.aj _ _ _ q20)) (@Cash.Proof.aj _ _ q22 _))
                             let q26 := Cash.Proof.pre q3 1 Cash.Proof.eps
                             have q27 := @Cash.Proof.cLeaf (Scale.R G) q8 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q3) q27
                             let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
                             let q30 := Cash.Proof.node q22 q29
                             let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                             let q32 := Cash.Proof.node q31 q16
                             let q33 := Cash.Proof.node q32 q20
                             have q34 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q8 q22 q29) (@Cash.Proof.aj (Scale.R G) q8 q30 q33)
                             have q36 := fun (q6 : q9 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q25 q28 q34) q6
                             have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q8) q28 (@Cash.Proof.azl (Scale.R G) q8 q29)
                             have q40 := fun (q37 : q9 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q38 q37
                             have q41 := And.right (@Cash.Rules.max_rule (Scale.R G) q8 q2 0)
                             have q43 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q44 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q45 := Cash.Proof.both _ _ _ _ _ _ _ q43 q44 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
                             have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ a b _ _ _ (@Cash.Proof.normAtom _ _ a) (@Cash.Proof.normNeg _ _ b q31 _ (@Cash.Proof.normAtom (Scale.R G) q8 b) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                               (@Cash.Proof.aj _ _ _ _)) q45
                             have q47 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q48 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q49 := Cash.Proof.both _ _ _ _ _ _ _ q47 q48 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
                             have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (|a - b|)) (Cash.Proof.normNeg _ _ _ q46 q49) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                             have q51 := And.right (@Cash.Rules.abs_rule (Scale.R G) q8 (a - b))
                             have q52 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 (And.left (And.right q51))
                             have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q8) (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
                             have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 D) q53 (@Cash.Proof.azr (Scale.R G) q8 q17)
                             have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q54 d
                             have q56 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL (Scale.R G) q8 q12) rfl
                             have q57 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R G) q8 4) (@Cash.Proof.normAtom (Scale.R G) q8 D) q56
                             have q58 := @Cash.Proof.cLeaf (Scale.R G) q8 q12 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                             let q59 := Cash.Proof.pre q4 1 Cash.Proof.eps
                             have q60 := @Cash.Proof.cLeaf (Scale.R G) q8 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q4) q60
                             let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                             let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
                             have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q3) q61 (@Cash.Proof.ajs (Scale.R G) q8 q62 q63)
                             let q65 := Cash.Proof.leaf ⟨0, 4, 0⟩ q12
                             have q66 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.node q63 q62) q65
                             have q67 := Cash.Proof.normSub _ _ _ _ _ q64 (Cash.Proof.normNeg _ _ _ q57 q58) q66
                             have q69 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub _ _ qi1 qi2 q16 q22 _ (@Cash.Proof.normAtom (Scale.R G) q8 qi1) (@Cash.Proof.normNeg _ _ qi2 _ q22 (@Cash.Proof.normAtom _ _ qi2) q11)
                               (@Cash.Proof.ajs _ _ q16 q22)) (@Cash.Proof.normAtom (Scale.R G) q8 a) (@Cash.Proof.left0 _ _ q22 q16 _ _ _ (@Cash.Proof.aj _ _ q22 _) (@Cash.Proof.aj _ _ _ q16))
                             have q70 := @Cash.Proof.cLeaf (Scale.R G) q8 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q71 := Cash.Proof.both _ _ _ _ _ _ _ q70 q43 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
                             have q72 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q73 := Cash.Proof.both _ _ _ _ _ _ _ q71 q72 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
                             have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q4) (Cash.Proof.normNeg _ _ _ q69 q73) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                             have q75 := @Cash.Rules.max_rule (Scale.R G) q8 (qi1 - qi2 + a) 0
                             have q76 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q74 (And.left q75)
                             let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                             have q78 := @Cash.Proof.cLeaf (Scale.R G) q8 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q79 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                             let q80 := Cash.Proof.node q62 q79
                             have q81 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q80
                             have q82 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q8 q62 q79) q81
                             let q83 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) q80
                             have q84 := Cash.Proof.both _ _ _ _ _ _ _ q78 q82 (@Cash.Proof.azl (Scale.R G) q8 q83)
                             have q85 := @Cash.Proof.aj (Scale.R G) q8 q83 (Cash.Proof.node q77 q65)
                             have q86 := Cash.Proof.both _ _ _ _ _ _ _ q84 (@Cash.Proof.ajs (Scale.R G) q8 q65 q77) q85
                             have q87 := @Cash.Proof.aLeaf (Scale.R G) q8 q12 (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
                             have q88 := @Cash.Proof.aj (Scale.R G) q8 q77 (Cash.Proof.leaf ⟨0, 3, 0⟩ q12)
                             have q89 := @Cash.Proof.aj (Scale.R G) q8 q83 (Cash.Proof.node q77 (Cash.Proof.leaf ⟨0, 3, 0⟩ q12))
                             have q90 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q87 q88) q89
                             have q92 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre |a - b| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q93 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (|a - b|)) q92
                             let q94 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |a - b| 1 Cash.Proof.eps)
                             have q95 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 D) q93 (@Cash.Proof.ajs (Scale.R G) q8 q17 q94)
                             have q96 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q95 eb
                             have q97 := @Cash.Proof.aLeaf (Scale.R G) q8 q12 (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                             have q98 := @Cash.Proof.aj (Scale.R G) q8 q94 (Cash.Proof.leaf ⟨3, 0, 0⟩ q12)
                             let q99 := Cash.Proof.node q94 (Cash.Proof.leaf ⟨3, 0, 0⟩ q12)
                             have q100 := @Cash.Proof.left1 (Scale.R G) _ q94 q17 q20 (Cash.Proof.leaf ⟨3, 0, 0⟩ q12) q99 q97 q98
                             have q101 := Cash.Proof.right1 _ _ _ _ _ q100 (@Cash.Proof.aj (Scale.R G) q8 q32 q99)
                             have q102 := @Cash.Proof.aj (Scale.R G) q8 q30 (Cash.Proof.node q32 q99)
                             have q104 := Cash.Proof.left0 _ _ _ _ _ q27 (@Cash.Proof.azl (Scale.R G) q8 q79)
                             have q105 := Cash.Proof.both _ _ _ _ _ _ _ q11 q104 (@Cash.Proof.azl (Scale.R G) q8 q79)
                             have q106 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q107 := Cash.Proof.right1 _ _ _ _ _ q106 (@Cash.Proof.azr (Scale.R G) q8 q31)
                             have q108 := @Cash.Proof.cLeaf (Scale.R G) q8 q12 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                             have q109 := @Cash.Proof.right1 (Scale.R G) _ q94 (Cash.Proof.leaf ⟨3, 0, 0⟩ q12) (Cash.Proof.leaf ⟨0, 3, 0⟩ q12) Cash.Proof.z q94 q108 (@Cash.Proof.azr (Scale.R G) q8 q94)
                             have q110 := @Cash.Proof.both (Scale.R G) _ q77 (Cash.Proof.leaf ⟨0, 3, 0⟩ q12) q32 q99 q31 q94 (Cash.Proof.node q31 q94) q107 q109 (@Cash.Proof.aj (Scale.R G) q8 q31 q94)
                             have q111 := @Cash.Proof.aj (Scale.R G) q8 q79 (Cash.Proof.node q31 q94)
                             have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 4, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q8 q12) rfl
                             have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR (Scale.R G) q8 q59) (@Eq.refl Bool true)
                             have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR (Scale.R G) q8 q26) (@Eq.refl Bool true)
                             let q119 := Cash.Proof.leaf ⟨0, 1, 3⟩ q59
                             let q120 := Cash.Proof.leaf ⟨1, 0, 3⟩ q26
                             have q121 := Cash.Proof.mulL _ _ _ _ _ _ q117 q118 (@Cash.Proof.aj (Scale.R G) q8 q119 q120)
                             have q122 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.node q119 q120) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                             have q124 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q4) q53 (@Cash.Proof.azr _ _ _)) (And.left (And.right q75))
                             have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR (Scale.R G) q8 q59) rfl
                             have q126 := @Cash.Proof.hmul (Scale.R G) _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (Cash.Proof.leaf ⟨1, 0, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 3⟩ q59) q124 (@Cash.Proof.hpos
                               (Scale.R G) q8 (⟨1, 0, 3⟩) rfl) q125
                             have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR (Scale.R G) q8 q26) rfl
                             have q129 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨1, 0, 3⟩ q59) (Cash.Proof.leaf ⟨0, 1, 3⟩ q26)
                             have q132 := @Cash.Proof.cLeaf (Scale.R G) q8 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q136 := fun (q1 : ¬q3 - q4 ≤ 4 * D) => have q68 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q67 (@Cash.Proof.negLE _ _ _ _ q1) :); have q91 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q55
                               (Cash.Proof.hadd _ _ _ _ _ q68 q76 q86) q90 :); have q114 := (fun (q42 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q30 q33)) => have q103 := (Cash.Proof.hadd _ _ _ _ _ q96 q42
                               (Cash.Proof.right1 _ _ _ _ _ q101 q102) :); have q112 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q91 q103 (Cash.Proof.both _ _ _ _ _ _ _ q105 q110 q111) :);
                               have q113 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q52 q112 (@Cash.Proof.both _ _ _ _ q79 _ _ _ _ q43 (@Cash.Proof.both _ _ _ _ q31 q94 _ _ _ q44 q92 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z))
                               (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q113 :) :); have q123 := (Cash.Proof.hmul _ _ _ _ _ q68 (@Cash.Proof.hpos (Scale.R G) q8 (⟨1, 0, 3⟩) rfl)
                               (Cash.Proof.mulL _ _ _ _ _ _ q121 q116 q122) :); have q134 := (fun (q115 : Cash.Proof.Holds Cash.Proof.Kind.eq q29) => have q128 := (@Cash.Proof.heqMul (Scale.R G) _ q29 (Cash.Proof.leaf
                               ⟨1, 0, 3⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 3⟩ q26) q115 q127 :); have q130 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q126 q128 q129 :);
                               have q131 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q123 q130 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.both _ _ q119 q120 _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q59 _ _
                               (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q26 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)) (@Cash.Proof.azl _ _ _)) :);
                               have q133 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q55 q131 q132 :); (Cash.Proof.hfalse q133 :) :); (Or.elim (Or.imp q36 q40 (And.right q41)) q114 q134 :)
                             exact Classical.byContradiction q136)
                          | (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 _ _
                             let q2 := qi1 + D - (qi2 + -D) + b
                             let q3 := max q2 0
                             let q4 := qi1 - qi2 + a
                             let q5 := max q4 0
                             have q7 := @Scale.instIsStrictOrderedRingR G
                             let q8 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q7 }
                             have q9 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 qi2) q9
                             let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi1 1 Cash.Proof.eps)
                             let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)
                             have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 qi1) q10 (@Cash.Proof.ajs (Scale.R G) q8 q11 q12)
                             let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                             have q15 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.node q12 q14) q11
                             have q16 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q8 q12 q14) q15
                             have q17 := Cash.Proof.normAdd _ _ _ _ _ q13 (@Cash.Proof.normAtom (Scale.R G) q8 a) q16
                             let q18 := Cash.Proof.pre q5 1 Cash.Proof.eps
                             have q19 := @Cash.Proof.cLeaf (Scale.R G) q8 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q5) q19
                             let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
                             let q22 := Cash.Proof.node q21 q14
                             have q23 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q8 q14 q21) (@Cash.Proof.aj (Scale.R G) q8 q12 q22)
                             let q24 := Cash.Proof.node q12 q22
                             have q25 := Cash.Proof.left0 _ _ _ _ _ q23 (@Cash.Proof.aj (Scale.R G) q8 q24 q11)
                             have q27 := fun (q6 : max q4 0 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q17 q20 q25) q6
                             have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q8) q20 (@Cash.Proof.azl (Scale.R G) q8 q21)
                             have q31 := fun (q28 : max q4 0 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q29 q28
                             have q32 := And.right (@Cash.Rules.max_rule (Scale.R G) q8 q4 0)
                             have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q8) (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
                             let q35 := Cash.Proof.pre D 1 Cash.Proof.eps
                             let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                             have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 D) q34 (@Cash.Proof.azr (Scale.R G) q8 q36)
                             have q38 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q37 d
                             have q39 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q40 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q41 := Cash.Proof.both _ _ _ _ _ _ _ q39 q40 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
                             have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ a b q14 _ _ (@Cash.Proof.normAtom (Scale.R G) q8 a) (@Cash.Proof.normNeg _ _ b _ _ (@Cash.Proof.normAtom _ _ b) (@Cash.Proof.cLeaf _ _ _ _ _ rfl))
                               (@Cash.Proof.aj _ _ q14 _)) q41
                             have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (|a - b|)) q42 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
                             have q44 := And.right (@Cash.Rules.abs_rule (Scale.R G) q8 (a - b))
                             have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 (And.left q44)
                             let q46 := Cash.Proof.pre q3 1 Cash.Proof.eps
                             let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                             have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q3) q20 (@Cash.Proof.ajs (Scale.R G) q8 q47 q21)
                             have q49 := @Cash.Proof.cLeaf (Scale.R G) q8 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q50 := @Cash.Proof.cLeaf (Scale.R G) q8 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q51 := @Cash.Proof.both (Scale.R G) _ q21 q47 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 1, 0⟩ q46) Cash.Proof.z Cash.Proof.z Cash.Proof.z q49 q50 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
                             have q52 := @Cash.Proof.azl (Scale.R G) q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 1, 0⟩ q46))
                             have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q8) (Cash.Proof.normNeg _ _ _ q48 q51) q52
                             have q56 := @Cash.Proof.cLeaf (Scale.R G) q8 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q57 := Cash.Proof.both _ _ _ _ _ _ _ q9 q56 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
                             have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd _ _ qi2 _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 qi2) (@Cash.Proof.normNeg _ _ D q36 _ (@Cash.Proof.normAtom (Scale.R G) q8 D)
                               (@Cash.Proof.cLeaf _ _ q35 _ _ rfl)) (@Cash.Proof.aj _ _ _ _)) q57
                             have q59 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 qi1) (@Cash.Proof.normAtom (Scale.R G) q8 D) (@Cash.Proof.aj (Scale.R G) q8 q11 q36)
                             have q60 := @Cash.Proof.aLeaf (Scale.R G) q8 q35 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q61 := @Cash.Proof.aj (Scale.R G) q8 q11 (Cash.Proof.leaf ⟨2, 0, 0⟩ q35)
                             have q62 := @Cash.Proof.aj (Scale.R G) q8 q12 (Cash.Proof.node q11 (Cash.Proof.leaf ⟨2, 0, 0⟩ q35))
                             have q63 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q60 q61) q62
                             have q64 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q59 q58 q63) (@Cash.Proof.normAtom (Scale.R G) q8 b) (@Cash.Proof.left1 _ _ q12 _ _ _ _ (@Cash.Proof.left0 _ _ q11 _ _ _ _
                               (@Cash.Proof.ajs _ _ q11 _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ q12 _))
                             have q65 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre qi2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q66 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q67 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q68 := Cash.Proof.both _ _ _ _ _ _ _ q66 q67 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
                             have q69 := @Cash.Proof.cLeaf (Scale.R G) q8 q35 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                             have q70 := Cash.Proof.both _ _ _ _ _ _ _ q68 q69 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
                             have q71 := Cash.Proof.both _ _ _ _ _ _ _ q65 q70 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
                             have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q3) (Cash.Proof.normNeg _ _ _ q64 q71) (@Cash.Proof.right1 _ _ _ _ q47 _ _ (@Cash.Proof.right1 _ _ _ _ q47 _ _
                               (@Cash.Proof.ajs _ _ q47 _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                             have q73 := @And.left (q2 ≤ max q2 0) (0 ≤ max q2 0 ∧ (max q2 0 = q2 ∨ max q2 0 = 0)) (@Cash.Rules.max_rule (Scale.R G) q8 q2 0)
                             have q74 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q72 q73
                             have q75 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre |a - b| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 (|a - b|)) q75
                             let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |a - b| 1 Cash.Proof.eps)
                             have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 D) q76 (@Cash.Proof.ajs (Scale.R G) q8 q36 q77)
                             have q79 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q78 eb
                             have q81 := @Cash.Proof.right0 (Scale.R G) _ q12 q77 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) Cash.Proof.z q77 q9 (@Cash.Proof.azl (Scale.R G) q8 q77)
                             have q82 := @Cash.Proof.right0 (Scale.R G) _ (Cash.Proof.node q12 q77) q22 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qi2 1 Cash.Proof.eps)) q77 (Cash.Proof.node q77 q22) q81 (@Cash.Proof.aj
                               (Scale.R G) q8 q77 q22)
                             have q83 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre qi1 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                             have q85 := Cash.Proof.left1 _ _ _ _ _ q83 (@Cash.Proof.azr (Scale.R G) q8 q84)
                             have q86 := @Cash.Proof.aLeaf (Scale.R G) q8 q35 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             let q87 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
                             let q88 := Cash.Proof.node q87 q47
                             have q89 := @Cash.Proof.left0 (Scale.R G) _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q35) q47 q36 q87 q88 q86 (@Cash.Proof.aj (Scale.R G) q8 q87 q47)
                             have q90 := Cash.Proof.both _ _ _ _ _ _ _ q85 q89 (@Cash.Proof.aj (Scale.R G) q8 q84 q88)
                             have q91 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.node q77 q22) (Cash.Proof.node q84 q88)
                             have q93 := @Cash.Proof.cLeaf (Scale.R G) q8 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q94 := Cash.Proof.both _ _ _ _ _ _ _ q19 q93 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
                             have q95 := Cash.Proof.both _ _ _ _ _ _ _ q75 q94 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
                             have q96 := @Cash.Proof.cLeaf (Scale.R G) q8 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q97 := @Cash.Proof.right1 (Scale.R G) _ q87 q47 (Cash.Proof.leaf ⟨0, 1, 0⟩ q46) Cash.Proof.z q87 q96 (@Cash.Proof.azr (Scale.R G) q8 q87)
                             have q98 := Cash.Proof.both _ _ _ _ _ _ _ q66 q97 (@Cash.Proof.azl (Scale.R G) q8 q87)
                             have q99 := Cash.Proof.both _ _ _ _ _ _ _ q95 q98 (@Cash.Proof.azl (Scale.R G) q8 q87)
                             have q101 := @Cash.Proof.cLeaf (Scale.R G) q8 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q3) q34 (@Cash.Proof.azr (Scale.R G) q8 q47)
                             have q106 := And.right (@Cash.Rules.max_rule (Scale.R G) q8 q2 0)
                             have q107 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q105 (And.left q106)
                             have q111 := fun (q1 : ¬0 ≤ q3 - q5) => have q54 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 (@Cash.Proof.negLE _ _ _ _ q1) :); have q55 := (Cash.Proof.hadd _ _ _ _ _ q45 q54
                               (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) :); have q103 := (fun
                               (q33 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q24 q11)) => have q80 := (Cash.Proof.hadd _ _ _ _ _ q79 q33 (@Cash.Proof.both _ _ q77 q36 q24 q11 _ _ _ (@Cash.Proof.right0 _ _ q12 q22 q77 _ _
                               (@Cash.Proof.ajs _ _ q77 q12) (@Cash.Proof.aj _ _ _ q22)) (@Cash.Proof.ajs _ _ q36 q11) (@Cash.Proof.aj _ _ _ _)) :); have q92 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q74 q80
                               (Cash.Proof.both _ _ _ _ _ _ _ q82 q90 q91) :); have q100 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q55 q92 q99 :);
                               have q102 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q38 q100 q101 :); (Cash.Proof.hfalse q102 :) :); have q109 := (fun (q104 : Cash.Proof.Holds Cash.Proof.Kind.eq q21) =>
                               have q108 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q107 (@Cash.Proof.hadd _ _ _ _ _ q21 _ q54 q104 (@Cash.Proof.left0 _ _ _ _ q21 _ _ q19 (@Cash.Proof.azl _ _ _))) q50 :); (Cash.Proof.hfalse q108 :) :);
                               (Or.elim (Or.imp q27 q31 (And.right q32)) q103 q109 :)
                             exact Classical.byContradiction q111)
                          | (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                             have q5 := fun (q1 : ¬0 ≤ 10 * S) => have q3 : ((10 * S) : (Scale.R G)) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination d + (1 / 10) * q3 + s : (0 : (Scale.R G)) < 0) :)
                             exact Classical.byContradiction q5))
end

variable {p : Concert}
variable {G : Scale} [Big G] {k : HX.Sig G} {C : HX G k} {V : C.Obj}

def Close (X Y : V.Flag) :=
  X.box certRadius ∧ X.finePt.shift (-(G.res step)) ≤ Y.finePt ∧
    Y.finePt ≤ X.finePt.shift (G.res step)

theorem close_self {X : V.Flag} (hx : X.box certRadius) : Close X X := by
  have d : 0 ≤ G.res step := by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 let q5 := Q 508500000
                                 let q6 := q5⁻¹
                                 let q7 := Tropic.Step.one q4
                                 let q9 := Slack 600000000
                                 let q10 := Tropic.Step.zero q4
                                 have q12 := fun (q8 : Tropic.Good q4 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q10 q9) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q9 true q8)
                                 have q13 := Tropic.Step.cmp_link q4 (Scale.v G) q9 q7 (@tall _ qi1) q12
                                 let q14 := Scale.R.val (Scale.res G step)
                                 let q15 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q14
                                 let q16 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => step - q14) (Tropic.fork q4 1 (fun h => q7) fun h => q15)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q14)
                                   fun h => q6) (Tropic.fork q4 5 (fun h => q5) fun h => q10)) }
                                 have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q16 1 q7 9 rfl rfl)
                                 have q18 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q17) 2
                                 have q23 := fun (q19 : Tropic.Good q4 false false q5) => have q20 := (Iff.mpr (Tropic.Step.inv_good q4 q5 q6 rfl false false) q19 :); have q21 := (Iff.mp (Tropic.Step.inv_good q4 q5 q6 rfl true true)
                                   (Tropic.Step.of_zero q4 q6 true q20) :); (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q10 q5) (@And.left _ _ (@Q_large _)) q21 :)
                                 have q24 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q16 5 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q16 4 q6 9 rfl rfl) rfl q23
                                 have q25 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q24)
                                 have q26 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q16 1 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 q5 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q13
                                 have q27 := Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.plus _ _ _ _ q25 _ q26)
                                 have q29 := fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) q6 q7) => have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 q7 9 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 q6 9 rfl rfl) q2 q13 _ q27
                                   (@Tropic.checked q4 q16 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :)
                                 have q30 := Tropic.Op.impApp _ _ (@Scale.res_approx G step) (Classical.byContradiction q29)
                                 have q31 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q7 (step - q14)) (@Iff.refl _) q30
                                 have q35 := fun (q33 : ¬Tropic.Good q4 true false q6) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q10 q5) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                   (Tropic.Step.inv_good q4 q5 q6 rfl true true) (@Tropic.Step.sign_cover q4 q6 q33))
                                 have q36 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q4 q16 4 q6 9 rfl rfl) (Classical.byContradiction q35)
                                 have q37 := Tropic.spot_intro q4 q16 0 (step - q14) 9 rfl rfl
                                 let q48 := Tropic.Step.two q4
                                 have q50 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q14))
                                 have q61 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q15 _ (Tropic.spot_intro q4 q16 2 q15 9 rfl rfl) q14 _ (Tropic.spot_intro q4 q16 3 q14 9 rfl rfl) q10 _
                                   (@Tropic.spot_intro q4 q16 6 q10 9 rfl rfl) (@Tropic.Op.subRow q4 q10 q14)))
                                 have q62 := Tropic.Lin.ofGood _ _ false q15 true _ _ (Tropic.spot_intro q4 q16 6 q10 9 rfl rfl) rfl
                                 have q70 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                 have q72 := fun (q1 : ¬0 ≤ Scale.res G step) => have q41 := (fun (q40 : Tropic.Good q4 true false q14) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q40) :); have q43 := (fun (q32 : ¬Tropic.Promo q4 true q14
                                   (step - q14)) => have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q37 q32) :);
                                   have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q16 _ q14 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 0 _ 9 rfl rfl) q14 _ (Tropic.spot_intro q4 q16 3 q14 9 rfl rfl) q6 _
                                   (Tropic.spot_intro q4 q16 4 q6 9 rfl rfl) (@Tropic.Op.subRow q4 q6 q14))) _ q38 :); (Tropic.Lin.finish q4 q16 true q14 false (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q4 q16 3 q14 9 rfl rfl)
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q39 0 (@Tropic.checked q4 q16 _ 9 rfl rfl) q41 :) :); have q44 := (Tropic.Step.promo_cmp _ _ _ _
                                   (Classical.byContradiction q43) :); have q47 := (fun (q45 : Tropic.Good q4 false false q14) => have q46 := (@Iff.mpr _ (Tropic.Good q4 true false q14) (@RTrop.le G 0 (Scale.res G step))
                                   (Tropic.Step.of_zero q4 q14 false q45) :); (q1 q46 :) :); have q54 := (fun (q51 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q14) => have q52 := (Tropic.Step.of_zero q4 q14 false (@Iff.mp _ _
                                   (@Tropic.Op.eqZero q4 q14) q51) :); have q53 := (@Iff.mpr _ (Tropic.Good q4 true false q14) (@RTrop.le G 0 (Scale.res G step)) q52 :); (q1 q53 :) :); have q55 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0
                                   (Scale.res G step)) (Iff.mpr q50 q54) :); have q57 := (fun (q49 : ¬Tropic.Cmp q4 (Scale.v G) q7 q15) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q15) (@Iff.refl _) q55 (@Iff.mpr _ _ (@Iff.refl _) q49) :);
                                   have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q16 2 q15 9 rfl rfl) (Classical.byContradiction q57) q13 (Tropic.Mag.rootMark q4
                                   (Scale.v G)) :); have q59 := (Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q4 q16 3 q14 9 rfl rfl) _ _ q37 q44 q47 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q65 := (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q57) q13 :); have q67 := (fun (q60 : ¬Tropic.Cmp q4 q48 q15 q14) => have q63 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q16 3 q14 9 rfl rfl) q60 :);
                                   have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) q62 (Tropic.Pack.spot (Nat.pow 9 3)) q63 :); (Tropic.Lin.finish q4 q16 false q15 true (Tropic.Pack.spot
                                   (Nat.pow 9 2)) (Tropic.spot_intro q4 q16 2 q15 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q64) 0
                                   (@Tropic.checked q4 q16 _ 9 rfl rfl) q65 :) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 2 q15 9 rfl rfl) _ _ (Tropic.spot_intro q4 q16 3 q14 9 rfl rfl)
                                   (Classical.byContradiction q67) q65 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q69 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q59 _ q68) :);
                                   have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q4 q16 1 q7 9 rfl rfl) q31 (Tropic.Step.cmp_link _ q48 _ _ q44 q47) _ q69 q70 :); (Tropic.Mag.finish _ _ q71 :)
                                 exact Classical.byContradiction q72)
  refine ⟨hx, ?_, ?_⟩
  · simpa only [Pt.shift_zero] using
      (Pt.shift_mono (le_refl X.finePt) (neg_nonpos.mpr d))
  · simpa only [Pt.shift_zero] using Pt.shift_mono (le_refl X.finePt) d

theorem close_round {X : V.Flag} (hx : X.box certRadius) :
    Close X (X.round (grid G).ends) := by
  have box : X.Within (grid G).lo (grid G).hi := by rw [mesh.lo,mesh.hi]; exact hx
  obtain ⟨l,r⟩ := box.round_bounds (md := by (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1
                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                   let q5 := Slack 600000000
                                   let q6 := Tropic.Step.zero q4
                                   have q8 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q5 true q2)
                                   have q9 := Tropic.Step.cmp_link q4 (Scale.v G) q5 (Tropic.Step.one q4) (@tall _ qi1) q8
                                   let q10 := Q 508500000
                                   have q11 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q10⁻¹) fun h => q10) }) 0 (Tropic.Step.one q4) 9 rfl rfl
                                   have q12 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q11)
                                   have q14 := Tropic.Step.inv_good q4 q10 (q10⁻¹) rfl true true
                                   have q15 := Tropic.Step.inv_good q4 q10 (q10⁻¹) rfl false false
                                   have q18 := fun (q13 : Tropic.Good q4 false false q10) => have q16 := (Tropic.Step.of_zero q4 (q10⁻¹) true (Iff.mpr q15 q13) :);
                                     (@Iff.mp (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 q6 q10) (@And.left _ _ (@Q_large _)) (Iff.mp q14 q16) :)
                                   have q19 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q10⁻¹) fun h => q10) }) 2 q10 9 rfl rfl
                                   have q20 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q10⁻¹) fun h => q10) }) 1 (q10⁻¹) 9 rfl rfl
                                   have q21 := Tropic.Mag.ofInv _ _ _ _ q19 _ _ q20 (@Eq.refl (Hy ℝ) (q10⁻¹)) q18
                                   have q22 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q21)
                                   have q23 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q11 _ _ q19 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q9
                                   have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q12 2) _ (Tropic.Mag.plus _ _ _ _ q22 _ q23)
                                   have q25 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q10⁻¹) fun h => q10) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                                   have q27 := fun (q1 : ¬Scale.Mod G step) => have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q20 q1 q9 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                   exact Classical.byContradiction q27)) (grid G).ends mesh.fine
  have e := Flag.finePt_mono l
  have d := Flag.finePt_mono r
  rw [Flag.finePt_shift,Scale.res_neg] at e
  rw [Flag.finePt_shift] at d
  exact ⟨hx,e,d⟩

set_option maxHeartbeats 4000000 in
theorem shake {X Y X' Y' : V.Flag}
    (cx : Close X X') (cy : Close Y Y')
    {a b : G.R} (al : |a| ≤ G.res certRadius) (eb : |a-b| ≤ G.res step) (k) :
    |hear k a X Y - hear k b X' Y'| ≤
      80 * G.res certRadius * G.res step * V.dim := by
  have d : 0 ≤ G.res step := by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                 have q4 := Tropic.Op.negRow q3 (Scale.R.val a - Scale.R.val b)
                                 let q5 := Scale.R.val (Scale.res G step)
                                 have q6 := Tropic.spot_intro q3 ({ base := 23, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b)) fun h => Scale.R.val a - Scale.R.val b)
                                                                      (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| (Scale.R.val a - Scale.R.val b))) (Tropic.fork q3 5 (Tropic.fork q3 4
                                   (fun h => |Scale.R.val (a - b)|) fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| (Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b))) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| q5)
                                   fun h => q5)) }) 0 (Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b)) 23 rfl rfl
                                 have q7 := Tropic.spot_intro q3 ({ base := 23, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b)) fun h => Scale.R.val a - Scale.R.val b)
                                                                      (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| (Scale.R.val a - Scale.R.val b))) (Tropic.fork q3 5 (Tropic.fork q3 4
                                   (fun h => |Scale.R.val (a - b)|) fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| (Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b))) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| q5)
                                   fun h => q5)) }) 1 (Scale.R.val a - Scale.R.val b) 23 rfl rfl
                                 have q8 := Tropic.spot_intro q3 ({ base := 23, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b)) fun h => Scale.R.val a - Scale.R.val b)
                                                                      (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| (Scale.R.val a - Scale.R.val b))) (Tropic.fork q3 5 (Tropic.fork q3 4
                                   (fun h => |Scale.R.val (a - b)|) fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| (Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b))) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| q5)
                                   fun h => q5)) }) 2 (Tropic.Step.zero q3) 23 rfl rfl
                                 have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 23 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro q3 _ 4 _ 23 rfl rfl) (@Tropic.Op.subRow q3 _ _))
                                 have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 q4) _ q9
                                 have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 23 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro q3 _ 4 _ 23 rfl rfl)
                                   (@Tropic.Op.subRow q3 _ _))) _ (@Tropic.Lin.rzTimes q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 6 _ 23 rfl rfl) q5 _ (@Tropic.spot_intro q3 _ 7 q5 23 rfl rfl) _ _
                                   (@Tropic.spot_intro q3 _ 4 _ 23 rfl rfl) (@Tropic.Op.subRow q3 _ q5)) 2)
                                 have q12 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                 have q13 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                                 have q14 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q8 q13)
                                 have q15 := Tropic.spot_intro q3 ({ base := 23, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b)) fun h => Scale.R.val a - Scale.R.val b)
                                                                       (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| (Scale.R.val a - Scale.R.val b))) (Tropic.fork q3 5 (Tropic.fork q3 4
                                   (fun h => |Scale.R.val (a - b)|) fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| (Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b))) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| q5)
                                   fun h => q5)) }) 6 (Tropic.Op.sub q3 |Scale.R.val (a - b)| q5) 23 rfl rfl
                                 have q16 := @Iff.mp (Scale.R.val |a - b| ≤ q5) (Tropic.Good q3 true true (Tropic.Op.sub q3 |Scale.R.val (a - b)| q5)) (Tropic.Op.leSub q3 (|Scale.R.val (a - b)|) q5) (@Iff.mp _ _ (@RTrop.le G _ _) eb)
                                 have q17 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q15 q16) 2
                                 have q18 := Tropic.Op.maxY q3 (Scale.R.val a - Scale.R.val b) (Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b))
                                 have q19 := Tropic.spot_intro q3 ({ base := 23, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b)) fun h => Scale.R.val a - Scale.R.val b)
                                                                       (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| (Scale.R.val a - Scale.R.val b))) (Tropic.fork q3 5 (Tropic.fork q3 4
                                   (fun h => |Scale.R.val (a - b)|) fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| (Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b))) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| q5)
                                   fun h => q5)) }) 5 (Tropic.Op.sub q3 |Scale.R.val (a - b)| (Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b))) 23 rfl rfl
                                 have q20 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Lin.ofGood _ _ true q5 false _ _ q19 q18) _ q17
                                 have q21 := Tropic.Op.maxX q3 (Scale.R.val a - Scale.R.val b) (Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b))
                                 have q22 := Tropic.spot_intro q3 ({ base := 23, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b)) fun h => Scale.R.val a - Scale.R.val b)
                                                                       (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| (Scale.R.val a - Scale.R.val b))) (Tropic.fork q3 5 (Tropic.fork q3 4
                                   (fun h => |Scale.R.val (a - b)|) fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| (Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b))) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| q5)
                                   fun h => q5)) }) 3 (Tropic.Op.sub q3 |Scale.R.val (a - b)| (Scale.R.val a - Scale.R.val b)) 23 rfl rfl
                                 have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Lin.ofGood _ _ true q5 false _ _ q22 q21) _ q20
                                 have q27 := fun (q1 : ¬0 ≤ Scale.res G step) => have q25 := (fun (q24 : Tropic.Good q3 true false q5) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q24) :);
                                   (Tropic.Lin.finish q3 ({ base := 23, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b)) fun h => Scale.R.val a - Scale.R.val b)
                                                              (Tropic.fork q3 2 (fun h => Tropic.Step.zero q3) fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| (Scale.R.val a - Scale.R.val b))) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h =>
                                      |Scale.R.val (a - b)|) fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| (Tropic.Op.neg q3 (Scale.R.val a - Scale.R.val b))) (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 |Scale.R.val (a - b)| q5) fun h =>
                                      q5)) }) true q5 false (Tropic.Pack.spot (Nat.pow 23 7)) (@Tropic.spot_intro _ _ 7 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) 2))) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q23) 1
                                      (@Tropic.checked q3 _ _ 23 rfl rfl) q25 :)
                                 exact Classical.byContradiction q27)
  have s : G.res step ≤ G.res certRadius := by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 _
                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                let q5 := Slack 600000000
                                                let q6 := Tropic.Step.zero q4
                                                have q8 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (@And.left _ _ (@Slack_growth _))
                                                  (Tropic.Step.of_zero q4 q5 true q2)
                                                let q9 := Tropic.Step.one q4
                                                have q10 := Tropic.Step.cmp_link q4 (Scale.v G) q5 q9 (@tall _ qi1) q8
                                                let q11 := Q 508000000
                                                have q12 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 (Q 508500000)) (Q 509999999)) (Scale.v G))
                                                have q13 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                                let q14 := certRadius - Scale.R.val (Scale.res G certRadius)
                                                have q15 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 508500000) fun h => Tropic.Step.cost q4
                                                                                      (Q 508500000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 5 (fun h => q5)
                                                                                      fun h => q11))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 8 (fun h => q14) fun h => Tropic.Op.sub q4
                                                  (Scale.R.val (Scale.res G step)) (Scale.R.val (Scale.res G certRadius)))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val (Scale.res G certRadius)) fun h => Scale.R.val
                                                  (Scale.res G step)) (Tropic.fork q4 12 (fun h => step - Scale.R.val (Scale.res G step)) fun h => (Q 508500000)⁻¹))) }) 2 (Tropic.Step.cost q4 (Q 508500000)) 15 rfl rfl
                                                have q16 := Tropic.Mag.marked _ _ _ _ _ q15 (Tropic.Mag.rightMark _ _ _ _ q13)
                                                have q17 := @Nat.le_of_ble_eq_true (Nat.succ 508000000) 508500000 rfl
                                                have q18 := @Iff.mp _ (¬Tropic.Cmp q4 q11 (Q 508500000) q9) (@Iff.refl _) (Q_gap q17)
                                                let q19 := Tropic.Step.two q4
                                                have q20 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 508500000) fun h => Tropic.Step.cost q4
                                                                                      (Q 508500000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 5 (fun h => q5)
                                                                                      fun h => q11))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 8 (fun h => q14) fun h => Tropic.Op.sub q4
                                                  (Scale.R.val (Scale.res G step)) (Scale.R.val (Scale.res G certRadius)))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val (Scale.res G certRadius)) fun h => Scale.R.val
                                                  (Scale.res G step)) (Tropic.fork q4 12 (fun h => step - Scale.R.val (Scale.res G step)) fun h => (Q 508500000)⁻¹))) }) 1 (Q 508500000) 15 rfl rfl
                                                have q21 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 (Q 508500000)) (Q 509999999)) (Scale.v G))
                                                have q22 := Tropic.Mag.weak _ _ _ q19 _ _ q20 _ _ q15 (Tropic.Step.cost_lb q4 (Q 508500000)) (Tropic.Step.cmp_z _ _ _ _ q18) q21
                                                have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q9 15 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q16 _ q22)
                                                have q24 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 508500000) fun h => Tropic.Step.cost q4
                                                                                      (Q 508500000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 5 (fun h => q5)
                                                                                      fun h => q11))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 8 (fun h => q14) fun h => Tropic.Op.sub q4
                                                  (Scale.R.val (Scale.res G step)) (Scale.R.val (Scale.res G certRadius)))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val (Scale.res G certRadius)) fun h => Scale.R.val
                                                  (Scale.res G step)) (Tropic.fork q4 12 (fun h => step - Scale.R.val (Scale.res G step)) fun h => (Q 508500000)⁻¹))) }) 0 q9 15 rfl rfl
                                                have q25 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 508500000) fun h => Tropic.Step.cost q4
                                                                                   (Q 508500000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 5 (fun h => q5)
                                                                                   fun h => q11))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 8 (fun h => q14) fun h => Tropic.Op.sub q4
                                                  (Scale.R.val (Scale.res G step)) (Scale.R.val (Scale.res G certRadius)))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val (Scale.res G certRadius)) fun h => Scale.R.val
                                                  (Scale.res G step)) (Tropic.fork q4 12 (fun h => step - Scale.R.val (Scale.res G step)) fun h => (Q 508500000)⁻¹))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) 15 rfl rfl
                                                have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q20 q18 q10 _ q23 q25
                                                have q27 := @Nat.le_of_ble_eq_true (Nat.succ 508500000) 509999999 rfl
                                                have q28 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 508500000) (Q 509999999) q9) (@Iff.refl _) (Q_gap q27)
                                                have q29 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 508500000) fun h => Tropic.Step.cost q4
                                                                                      (Q 508500000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 5 (fun h => q5)
                                                                                      fun h => q11))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 8 (fun h => q14) fun h => Tropic.Op.sub q4
                                                  (Scale.R.val (Scale.res G step)) (Scale.R.val (Scale.res G certRadius)))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val (Scale.res G certRadius)) fun h => Scale.R.val
                                                  (Scale.res G step)) (Tropic.fork q4 12 (fun h => step - Scale.R.val (Scale.res G step)) fun h => (Q 508500000)⁻¹))) }) 3 (Q 509999999) 15 rfl rfl
                                                have q30 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 508500000) fun h => Tropic.Step.cost q4
                                                                                      (Q 508500000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 5 (fun h => q5)
                                                                                      fun h => q11))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 8 (fun h => q14) fun h => Tropic.Op.sub q4
                                                  (Scale.R.val (Scale.res G step)) (Scale.R.val (Scale.res G certRadius)))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val (Scale.res G certRadius)) fun h => Scale.R.val
                                                  (Scale.res G step)) (Tropic.fork q4 12 (fun h => step - Scale.R.val (Scale.res G step)) fun h => (Q 508500000)⁻¹))) }) 4 (Tropic.Step.cost q4 (Q 509999999)) 15 rfl rfl
                                                have q31 := Tropic.Mag.weak _ _ _ q19 _ _ q29 _ _ q30 (Tropic.Step.cost_lb q4 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q28) q21
                                                have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12))) _ q31
                                                have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q24)) _ q32
                                                have q34 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 508500000) fun h => Tropic.Step.cost q4
                                                                                   (Q 508500000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 5 (fun h => q5)
                                                                                   fun h => q11))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 8 (fun h => q14) fun h => Tropic.Op.sub q4
                                                  (Scale.R.val (Scale.res G step)) (Scale.R.val (Scale.res G certRadius)))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val (Scale.res G certRadius)) fun h => Scale.R.val
                                                  (Scale.res G step)) (Tropic.fork q4 12 (fun h => step - Scale.R.val (Scale.res G step)) fun h => (Q 508500000)⁻¹))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                                have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q29 q28 q10 _ q33 q34
                                                have q36 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999999) q5 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (@Tropic.spot_intro q4 _ 5 q5 15 rfl rfl) q36 q10 _ (@Tropic.Mag.weak q4 _ _ _ q5 _ (@Tropic.spot_intro q4 _ 5 q5 15 rfl rfl) q9 _ q24
                                                  (@tall _ qi1) q8 (@Tropic.Mag.rightMark q4 _ _ _ q12)) (@Tropic.checked q4 _ _ 15 rfl rfl)
                                                have q38 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q35) q37
                                                have q42 := Tropic.Op.subRow q4 ((Q 508500000)⁻¹) (Scale.R.val (Scale.res G step))
                                                have q43 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 508500000) fun h => Tropic.Step.cost q4
                                                                                      (Q 508500000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 5 (fun h => q5)
                                                                                      fun h => q11))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 8 (fun h => q14) fun h => Tropic.Op.sub q4
                                                  (Scale.R.val (Scale.res G step)) (Scale.R.val (Scale.res G certRadius)))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val (Scale.res G certRadius)) fun h => Scale.R.val
                                                  (Scale.res G step)) (Tropic.fork q4 12 (fun h => step - Scale.R.val (Scale.res G step)) fun h => (Q 508500000)⁻¹))) }) 12 (step - Scale.R.val (Scale.res G step)) 15 rfl rfl
                                                have q44 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 508500000) fun h => Tropic.Step.cost q4
                                                                                      (Q 508500000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 5 (fun h => q5)
                                                                                      fun h => q11))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 8 (fun h => q14) fun h => Tropic.Op.sub q4
                                                  (Scale.R.val (Scale.res G step)) (Scale.R.val (Scale.res G certRadius)))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val (Scale.res G certRadius)) fun h => Scale.R.val
                                                  (Scale.res G step)) (Tropic.fork q4 12 (fun h => step - Scale.R.val (Scale.res G step)) fun h => (Q 508500000)⁻¹))) }) 11 (Scale.R.val (Scale.res G step)) 15 rfl rfl
                                                have q45 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 508500000) fun h => Tropic.Step.cost q4
                                                                                      (Q 508500000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 5 (fun h => q5)
                                                                                      fun h => q11))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 8 (fun h => q14) fun h => Tropic.Op.sub q4
                                                  (Scale.R.val (Scale.res G step)) (Scale.R.val (Scale.res G certRadius)))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val (Scale.res G certRadius)) fun h => Scale.R.val
                                                  (Scale.res G step)) (Tropic.fork q4 12 (fun h => step - Scale.R.val (Scale.res G step)) fun h => (Q 508500000)⁻¹))) }) 13 ((Q 508500000)⁻¹) 15 rfl rfl
                                                have q46 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q43 _ _ q44 _ _ q45 q42)
                                                have q47 := Tropic.Op.subRow q4 q11 (Scale.R.val (Scale.res G certRadius))
                                                have q48 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 508500000) fun h => Tropic.Step.cost q4
                                                                                      (Q 508500000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 5 (fun h => q5)
                                                                                      fun h => q11))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 8 (fun h => q14) fun h => Tropic.Op.sub q4
                                                  (Scale.R.val (Scale.res G step)) (Scale.R.val (Scale.res G certRadius)))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val (Scale.res G certRadius)) fun h => Scale.R.val
                                                  (Scale.res G step)) (Tropic.fork q4 12 (fun h => step - Scale.R.val (Scale.res G step)) fun h => (Q 508500000)⁻¹))) }) 8 q14 15 rfl rfl
                                                have q49 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 508500000) fun h => Tropic.Step.cost q4
                                                                                      (Q 508500000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 5 (fun h => q5)
                                                                                      fun h => q11))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 8 (fun h => q14) fun h => Tropic.Op.sub q4
                                                  (Scale.R.val (Scale.res G step)) (Scale.R.val (Scale.res G certRadius)))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val (Scale.res G certRadius)) fun h => Scale.R.val
                                                  (Scale.res G step)) (Tropic.fork q4 12 (fun h => step - Scale.R.val (Scale.res G step)) fun h => (Q 508500000)⁻¹))) }) 10 (Scale.R.val (Scale.res G certRadius)) 15 rfl rfl
                                                have q50 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 508500000) fun h => Tropic.Step.cost q4
                                                                                      (Q 508500000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 5 (fun h => q5)
                                                                                      fun h => q11))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 8 (fun h => q14) fun h => Tropic.Op.sub q4
                                                  (Scale.R.val (Scale.res G step)) (Scale.R.val (Scale.res G certRadius)))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val (Scale.res G certRadius)) fun h => Scale.R.val
                                                  (Scale.res G step)) (Tropic.fork q4 12 (fun h => step - Scale.R.val (Scale.res G step)) fun h => (Q 508500000)⁻¹))) }) 6 q11 15 rfl rfl
                                                have q51 := Tropic.Lin.rzPlus _ _ _ q46 _ (Tropic.Lin.radd _ _ _ _ q48 _ _ q49 _ _ q50 q47)
                                                have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 9 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 10 _ 15 rfl rfl) _ _
                                                  (@Tropic.spot_intro q4 _ 11 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q51
                                                have q56 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 508500000) fun h => Tropic.Step.cost q4
                                                                                      (Q 508500000))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 5 (fun h => q5)
                                                                                      fun h => q11))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 8 (fun h => q14) fun h => Tropic.Op.sub q4
                                                  (Scale.R.val (Scale.res G step)) (Scale.R.val (Scale.res G certRadius)))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val (Scale.res G certRadius)) fun h => Scale.R.val
                                                  (Scale.res G step)) (Tropic.fork q4 12 (fun h => step - Scale.R.val (Scale.res G step)) fun h => (Q 508500000)⁻¹))) }) 9 (Tropic.Op.sub q4 (Scale.R.val (Scale.res G step)) (Scale.R.val
                                                  (Scale.res G certRadius))) 15 rfl rfl
                                                have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ q11 _ (@Tropic.Mag.ofUnit q4 _ q11 _ (@Tropic.Mag.ofOne q4 _ _ q24)) 2) _ (@Tropic.Mag.ofUnit q4 _ q11 _ (@Tropic.Mag.negUnit q4 _ _
                                                  (@Tropic.Mag.ofInv q4 _ _ _ q20 _ _ q45 rfl (Tropic.Step.cmp_z _ _ _ _ q18))))
                                                have q61 := Tropic.Mag.strong _ _ q11 _ _ _ q24 _ _ q50 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
                                                have q64 := fun (q62 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 q6 q11) (@And.left _ _ (@Q_large _))
                                                  (Tropic.Step.of_zero q4 q11 true q62)
                                                have q68 := fun (q59 : Tropic.Cmp q4 q19 q11 (Q 508500000)⁻¹) => have q65 := (Tropic.Mag.weak _ _ _ _ _ _ q50 _ _ q45 q59 q64 (Tropic.Mag.twoMark q4 q11) :);
                                                  have q66 := (Tropic.Mag.plus _ _ _ _ q60 _ (Tropic.Mag.plus _ _ _ _ q61 _ q65) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q20 q18 q10 _ q66
                                                  (@Tropic.checked q4 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :)
                                                have q71 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q24 _ _ q20 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
                                                have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofInv q4 _ _ _ q20 _ _ q45 rfl (Tropic.Step.cmp_z _ _ _ _ q18)))) _ q71
                                                have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q24)) 2) _ q72
                                                have q75 := fun (q70 : ¬Tropic.Cmp q4 (Scale.v G) (Q 508500000)⁻¹ q9) => have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q45 q70 q10 _ q73 (@Tropic.checked q4 _ _ 15 rfl rfl) :);
                                                  (Tropic.Mag.finish _ _ q74 :)
                                                have q76 := Tropic.Op.impApp _ _ (@Scale.res_approx G step) (Classical.byContradiction q75)
                                                have q77 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q9 (step - Scale.R.val (Scale.res G step))) (@Iff.refl _) q76
                                                have q79 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q24 _ _ q50 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
                                                have q82 := fun (q69 : Tropic.Promo q4 false q11 (step - Scale.R.val (Scale.res G step))) => have q78 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q69) q64 :);
                                                  have q80 := (Tropic.Mag.plus _ _ _ _ q79 _ (@Tropic.Mag.weak q4 _ _ q19 q11 _ q50 _ _ q43 (Tropic.Step.promo_cmp _ _ _ _ q69) q64 (@Tropic.Mag.twoMark q4 _)) :);
                                                  have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q24 q77 q78 _ q80 (@Tropic.checked q4 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q81 :)
                                                have q92 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q24)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ q11 _
                                                  (@Tropic.spot_intro q4 _ 7 _ 15 rfl rfl) (@Tropic.Mag.leftMark q4 _ q11 _ q13)) _ (@Tropic.Mag.weak q4 _ _ q19 q11 _ q50 _ _ (@Tropic.spot_intro q4 _ 7 _ 15 rfl rfl)
                                                  (@Tropic.Step.cost_lb q4 q11) q64 q21))
                                                have q95 := fun (q1 : ¬Scale.res G step ≤ Scale.res G certRadius) => have q55 := (fun (q53 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Scale.R.val (Scale.res G step)) (Scale.R.val
                                                  (Scale.res G certRadius)))) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q53))) :);
                                                  have q57 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q56 (Classical.byContradiction q55) :); have q58 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q52) (Tropic.Pack.spot
                                                  (Nat.pow 15 9)) q57 :); have q86 := (fun (q41 : ¬Tropic.Promo q4 true q11 q14) => have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 12))
                                                  (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q43 q82) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (@Tropic.Lin.ofNotPromo q4 _ q11 _ q14 _ q48 q41) :); have q84 := (Tropic.Lin.plus _ _ _ _
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q45 q68) _ q83 :); (Tropic.Lin.finish q4
                                                  ({ base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 508500000) fun h => Tropic.Step.cost q4 (Q 508500000)))
                                                       (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 5 (fun h => q5) fun h => q11))) (Tropic.fork q4 9
                                                  (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q11) (Tropic.fork q4 8 (fun h => q14) fun h => Tropic.Op.sub q4 (Scale.R.val (Scale.res G step)) (Scale.R.val (Scale.res G certRadius))))
                                                  (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Scale.R.val (Scale.res G certRadius)) fun h => Scale.R.val (Scale.res G step)) (Tropic.fork q4 12 (fun h => step - Scale.R.val
                                                  (Scale.res G step)) fun h => (Q 508500000)⁻¹))) }) true q11 true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro q4 _ 6 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 15 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 15 6)))))) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q84) 0 (@Tropic.checked q4 _ _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q6 q11) (@And.left _ _
                                                  (@Q_large _))) :) :); have q87 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q86) :); have q89 := (fun (q40 : ¬Tropic.Cmp q4 (Scale.v G) q9 q14) =>
                                                  have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 8 q14 15 rfl rfl) _ _ q24 q40 (Tropic.Step.cmp_link _ q19 _ _ q87 q64) _ (@Tropic.Mag.plus q4 _ _ _ q79 _
                                                  (@Tropic.Mag.weak q4 _ _ q19 q11 _ q50 q14 _ q48 q87 q64 (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :) :); have q91 := (fun
                                                  (q39 : Tropic.Cmp q4 (Scale.v G) q11 q9) => @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q9 q14) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) q39)
                                                  (Classical.byContradiction q89) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (@Tropic.spot_intro q4 _ 6 q11 15 rfl rfl) q91 q10 _ q92 (@Tropic.checked q4 _ _ 15 rfl rfl) :);
                                                  (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q93) :)
                                                exact Classical.byContradiction q95)
  have sx := cx.1.finePt (by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 _
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Slack 600000000
                              let q6 := Tropic.Step.zero q4
                              have q8 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q5 true q2)
                              let q9 := Tropic.Step.one q4
                              have q10 := Tropic.Step.cmp_link q4 (Scale.v G) q5 q9 (@tall _ qi1) q8
                              let q11 := Q 508000000
                              have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 3
                                (fun h => q5) (Tropic.fork q4 4 (fun h => q11) fun h => Tropic.Step.cost q4 q11)) }) 2 (Tropic.Step.cost q4 (Q 509999999)) 7 rfl rfl
                              have q13 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 (Q 509999999)) (Scale.v G))
                              have q14 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                              have q15 := @Nat.le_of_ble_eq_true (Nat.succ 508000000) 509999999 rfl
                              have q16 := @Iff.mp _ (¬Tropic.Cmp q4 q11 (Q 509999999) q9) (@Iff.refl _) (Q_gap q15)
                              let q17 := Tropic.Step.two q4
                              have q18 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 3
                                (fun h => q5) (Tropic.fork q4 4 (fun h => q11) fun h => Tropic.Step.cost q4 q11)) }) 1 (Q 509999999) 7 rfl rfl
                              have q19 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 (Q 509999999)) (Scale.v G))
                              have q20 := Tropic.Mag.weak _ _ _ q17 _ _ q18 _ _ q12 (Tropic.Step.cost_lb q4 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q16) q19
                              have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q12 q14) _ q20
                              have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q9 7 rfl rfl))) _ q21
                              have q23 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 3
                                (fun h => q5) (Tropic.fork q4 4 (fun h => q11) fun h => Tropic.Step.cost q4 q11)) }) 0 q9 7 rfl rfl
                              have q24 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 3
                                (fun h => q5) (Tropic.fork q4 4 (fun h => q11) fun h => Tropic.Step.cost q4 q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 7 1))))))) 7 rfl rfl
                              have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q18 q16 q10 _ q22 q24
                              have q26 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999999) q5 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                              have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (@Tropic.spot_intro q4 _ 3 q5 7 rfl rfl) q26 q10 _ (@Tropic.Mag.weak q4 _ _ _ q5 _ (@Tropic.spot_intro q4 _ 3 q5 7 rfl rfl) q9 _ q23 (@tall _ qi1) q8
                                (@Tropic.Mag.rightMark q4 _ _ _ q13)) (@Tropic.checked q4 _ _ 7 rfl rfl)
                              have q30 := fun (q28 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 q6 q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q11 true q28)
                              have q31 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 3
                                (fun h => q5) (Tropic.fork q4 4 (fun h => q11) fun h => Tropic.Step.cost q4 q11)) }) 4 q11 7 rfl rfl
                              have q32 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 3
                                (fun h => q5) (Tropic.fork q4 4 (fun h => q11) fun h => Tropic.Step.cost q4 q11)) }) 5 (Tropic.Step.cost q4 q11) 7 rfl rfl
                              have q33 := Tropic.Mag.weak _ _ _ q17 _ _ q31 _ _ q32 (Tropic.Step.cost_lb q4 q11) q30 q19
                              have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q11 _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ q11 _ (Tropic.Mag.leftMark _ _ _ _ q13))) _ q33
                              have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q23)) _ q34
                              have q38 := fun (q1 : ¬Scale.Mod G certRadius) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (@Tropic.spot_intro q4 _ 4 q11 7 rfl rfl) q1 q10 _ q35 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                have q37 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q27) q36 :); (Tropic.Mag.finish _ _ q37 :)
                              exact Classical.byContradiction q38))
  have sy := cy.1.finePt (by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 _
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Slack 600000000
                              let q6 := Tropic.Step.zero q4
                              have q8 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q5 true q2)
                              let q9 := Tropic.Step.one q4
                              have q10 := Tropic.Step.cmp_link q4 (Scale.v G) q5 q9 (@tall _ qi1) q8
                              let q11 := Q 508000000
                              have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 3
                                (fun h => q5) (Tropic.fork q4 4 (fun h => q11) fun h => Tropic.Step.cost q4 q11)) }) 2 (Tropic.Step.cost q4 (Q 509999999)) 7 rfl rfl
                              have q13 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 (Q 509999999)) (Scale.v G))
                              have q14 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                              have q15 := @Nat.le_of_ble_eq_true (Nat.succ 508000000) 509999999 rfl
                              have q16 := @Iff.mp _ (¬Tropic.Cmp q4 q11 (Q 509999999) q9) (@Iff.refl _) (Q_gap q15)
                              let q17 := Tropic.Step.two q4
                              have q18 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 3
                                (fun h => q5) (Tropic.fork q4 4 (fun h => q11) fun h => Tropic.Step.cost q4 q11)) }) 1 (Q 509999999) 7 rfl rfl
                              have q19 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 (Q 509999999)) (Scale.v G))
                              have q20 := Tropic.Mag.weak _ _ _ q17 _ _ q18 _ _ q12 (Tropic.Step.cost_lb q4 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q16) q19
                              have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q12 q14) _ q20
                              have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q9 7 rfl rfl))) _ q21
                              have q23 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 3
                                (fun h => q5) (Tropic.fork q4 4 (fun h => q11) fun h => Tropic.Step.cost q4 q11)) }) 0 q9 7 rfl rfl
                              have q24 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 3
                                (fun h => q5) (Tropic.fork q4 4 (fun h => q11) fun h => Tropic.Step.cost q4 q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 7 1))))))) 7 rfl rfl
                              have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q18 q16 q10 _ q22 q24
                              have q26 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999999) q5 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                              have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (@Tropic.spot_intro q4 _ 3 q5 7 rfl rfl) q26 q10 _ (@Tropic.Mag.weak q4 _ _ _ q5 _ (@Tropic.spot_intro q4 _ 3 q5 7 rfl rfl) q9 _ q23 (@tall _ qi1) q8
                                (@Tropic.Mag.rightMark q4 _ _ _ q13)) (@Tropic.checked q4 _ _ 7 rfl rfl)
                              have q30 := fun (q28 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 q6 q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q11 true q28)
                              have q31 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 3
                                (fun h => q5) (Tropic.fork q4 4 (fun h => q11) fun h => Tropic.Step.cost q4 q11)) }) 4 q11 7 rfl rfl
                              have q32 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q4 (Q 509999999))) (Tropic.fork q4 3
                                (fun h => q5) (Tropic.fork q4 4 (fun h => q11) fun h => Tropic.Step.cost q4 q11)) }) 5 (Tropic.Step.cost q4 q11) 7 rfl rfl
                              have q33 := Tropic.Mag.weak _ _ _ q17 _ _ q31 _ _ q32 (Tropic.Step.cost_lb q4 q11) q30 q19
                              have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q11 _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ q11 _ (Tropic.Mag.leftMark _ _ _ _ q13))) _ q33
                              have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q23)) _ q34
                              have q38 := fun (q1 : ¬Scale.Mod G certRadius) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (@Tropic.spot_intro q4 _ 4 q11 7 rfl rfl) q1 q10 _ q35 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                have q37 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q27) q36 :); (Tropic.Mag.finish _ _ q37 :)
                              exact Classical.byContradiction q38))
  rw [← mass_fine]
  unfold hear
  split
  · refine le_trans (shake_tail sx sy cx.2 cy.2 d s al eb) ?_
    gcongr <;> (first
                | (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 _
                   have q5 := fun (q1 : ¬0 ≤ Obj.mass (Obj.fine V)) => have q2 : (0 : (Scale.R G)) ≤ (Obj.mass (Obj.fine V)) := ((@Obj.mass_nonneg G (views C G) (Obj.fine V)) :);
                     have q3 : ((Obj.mass (Obj.fine V)) : (Scale.R G)) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q2 + q3 : (0 : (Scale.R G)) < 0) :)
                   exact Classical.byContradiction q5)
                | (set_option backward.isDefEq.respectTransparency false in
                   have q4 := fun (q1 : ¬0 ≤ Scale.res G certRadius) => have q2 : ((Scale.res G certRadius) : (Scale.R G)) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination d + s + q2 : (0 : (Scale.R G)) < 0) :)
                   exact Classical.byContradiction q4)
                | (set_option backward.isDefEq.respectTransparency false in
                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 38)
                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 78)
                   have q6 := fun (q1 : @Not (@LE.le (Scale.R G) _ 40 80)) => have q4 : (80 : (Scale.R G)) < 40 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q4 : (0 : (Scale.R G)) < 0) :)
                   exact Classical.byContradiction q6))
  · have e (U W : V.Flag) : U.d W ^ 2 =
        U.finePt.tail W.finePt 0 ^ 2 + W.finePt.tail U.finePt 0 ^ 2 := by
      simpa using! (U.finePt.tail_sum W.finePt 0).symm
    have z : |(0 : G.R)| ≤ G.res certRadius := by (set_option backward.isDefEq.respectTransparency false in
                                                   have q3 := @Scale.instIsStrictOrderedRingR G
                                                   let q4 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
                                                   have q5 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre |0| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (|0|)) q5
                                                   have q7 := @Cash.Proof.azl (Scale.R G) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |0| 1 Cash.Proof.eps))
                                                   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q4) q6 q7
                                                   have q10 := fun (q2 : @Eq (Scale.R G) (|0|) 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q8 q2
                                                   have q13 := fun (q11 : @Eq (Scale.R G) (|0|) (-0)) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero
                                                     (Scale.R G) q4) (@Cash.Proof.azl _ _ _)) q6 q7) q11
                                                   have q14 := And.right (@Cash.Rules.abs_rule (Scale.R G) q4 0)
                                                   have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q4)
                                                     (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) d
                                                   have q17 := @Cash.Proof.normAtom (Scale.R G) q4 (Scale.res G certRadius)
                                                   have q18 := @Cash.Proof.normAtom (Scale.R G) q4 (Scale.res G step)
                                                   have q19 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre (Scale.res G step) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q20 := @Cash.Proof.ajs (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Scale.res G certRadius) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                     (Scale.res G step) 1 Cash.Proof.eps))
                                                   have q21 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q18 q19) q20
                                                   have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 s
                                                   have q23 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre (Scale.res G certRadius) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q24 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |0| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                     (Scale.res G certRadius) 1 Cash.Proof.eps))
                                                   have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (|0|)) (Cash.Proof.normNeg _ _ _ q17 q23) q24
                                                   have q32 := fun (q1 : ¬|0| ≤ Scale.res G certRadius) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (Cash.Proof.negLE _ _ _ q1) :);
                                                     have q27 := (Cash.Proof.hadd _ _ _ _ _ q22 q26 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) q23 (@Cash.Proof.azr _ _ _)) :); have q30 := (fun (q15 : @Cash.Proof.Holds
                                                     (Scale.R G) _ Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |0| 1 Cash.Proof.eps))) => have q28 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q27 q15
                                                     (@Cash.Proof.left1 _ _ _ _ _ _ _ q5 (@Cash.Proof.azr _ _ _)) :); have q29 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q28 q19 :); (Cash.Proof.hfalse q29 :) :);
                                                     (Or.elim (Or.imp q10 q13 (And.right (And.right q14))) q30 q30 :)
                                                   exact Classical.byContradiction q32)
    have w : |(0 : G.R)-0| ≤ G.res step := by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 : (Scale.R G) := 0 - 0
                                               have q4 := @Scale.instIsStrictOrderedRingR G
                                               let q5 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q4 }
                                               have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q5) (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
                                               have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Scale.R G) q5) q6 (@Cash.Proof.azl (Scale.R G) q5 Cash.Proof.z)
                                               have q8 := @Cash.Proof.cLeaf (Scale.R G) q5 (Cash.Proof.pre |q2| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (|q2|)) q8
                                               have q10 := @Cash.Proof.azl (Scale.R G) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |q2| 1 Cash.Proof.eps))
                                               have q12 := fun (q3 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q7 q9 q10) q3
                                               have q15 := fun (q13 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normNeg _ _ q2 _ _ q7 (@Cash.Proof.azl
                                                 (Scale.R G) q5 Cash.Proof.z)) q9 q10) q13
                                               have q16 := And.right (@Cash.Rules.abs_rule (Scale.R G) q5 q2)
                                               have q18 := @Cash.Proof.normAtom (Scale.R G) q5 (Scale.res G step)
                                               have q19 := @Cash.Proof.cLeaf (Scale.R G) q5 (Cash.Proof.pre (Scale.res G step) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q20 := @Cash.Proof.aj (Scale.R G) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre |q2| 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Scale.res G step) 1 Cash.Proof.eps))
                                               have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q5 (|q2|)) (Cash.Proof.normNeg _ _ _ q18 q19) q20
                                               have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q18 q6 (@Cash.Proof.azr _ _ _)) d
                                               have q28 := fun (q1 : ¬|q2| ≤ Scale.res G step) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (Cash.Proof.negLE _ _ _ q1) :); have q26 := (fun
                                                 (q17 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |q2| 1 Cash.Proof.eps))) => have q23 := (Cash.Proof.hadd _ _ _ _ _ q22 q17
                                                 (@Cash.Proof.left0 _ _ _ _ _ _ _ q8 (@Cash.Proof.azl _ _ _)) :); have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q24 q23 q19 :); (Cash.Proof.hfalse q25 :) :);
                                                 (Or.elim (Or.imp q12 q15 (And.right (And.right q16))) q26 q26 :)
                                               exact Classical.byContradiction q28)
    rw [e,e]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := Pt.tail (Flag.finePt X) (Flag.finePt Y) 0
     let q3 := q2 ^ 2
     let q4 := Pt.tail (Flag.finePt Y) (Flag.finePt X) 0
     let q5 := q4 ^ 2
     let q6 := Pt.tail (Flag.finePt X') (Flag.finePt Y') 0
     let q7 := q6 ^ 2
     let q8 := Pt.tail (Flag.finePt Y') (Flag.finePt X') 0
     let q9 := q8 ^ 2
     let q10 := q3 + q5 - (q7 + q9)
     let q11 := |q10|
     have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 78)
     let q13 := Scale.res G certRadius
     let q14 := Scale.res G step
     have q16 := @Scale.instIsStrictOrderedRingR G
     let q17 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q16 }
     let q18 := |q10|
     have q19 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R G) q17 q2)
     have q20 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R G) q17 Cash.Proof.eps)
     have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
     have q22 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R G) q17 q4)
     have q23 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R G) q17 Cash.Proof.eps)
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
     let q25 := Cash.Proof.pre q2 2 Cash.Proof.eps
     let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
     let q27 := Cash.Proof.pre q4 2 Cash.Proof.eps
     let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
     have q29 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q19 q21) (Cash.Proof.powDouble _ _ _ _ q22 q24) (@Cash.Proof.ajs (Scale.R G) q17 q26 q28)
     have q30 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R G) q17 q6)
     have q31 := Cash.Proof.preB q6 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R G) q17 Cash.Proof.eps)
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
     have q33 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Scale.R G) q17 q8)
     have q34 := Cash.Proof.preB q8 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R G) q17 Cash.Proof.eps)
     have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
     let q36 := Cash.Proof.pre q6 2 Cash.Proof.eps
     let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
     let q38 := Cash.Proof.pre q8 2 Cash.Proof.eps
     let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
     have q40 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q30 q32) (Cash.Proof.powDouble _ _ _ _ q33 q35) (@Cash.Proof.ajs (Scale.R G) q17 q37 q39)
     have q41 := @Cash.Proof.cLeaf (Scale.R G) q17 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q42 := @Cash.Proof.cLeaf (Scale.R G) q17 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q43 := Cash.Proof.both _ _ _ _ _ _ _ q41 q42 (@Cash.Proof.azl (Scale.R G) q17 Cash.Proof.z)
     have q44 := Cash.Proof.normSub _ _ _ _ _ q29 (Cash.Proof.normNeg _ _ _ q40 q43) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ q28 q26 _ _ _ (@Cash.Proof.aj _ _ q28 _) (@Cash.Proof.aj _ _ _ q26)) (@Cash.Proof.aj _ _ _ _))
     let q45 := Cash.Proof.pre q11 1 Cash.Proof.eps
     have q46 := @Cash.Proof.cLeaf (Scale.R G) q17 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q17 q11) q46
     let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
     let q49 := Cash.Proof.node q48 (Cash.Proof.node (Cash.Proof.node q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)) q26)
     let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
     have q51 := Cash.Proof.normSub _ _ _ _ _ q44 q47 (@Cash.Proof.aj (Scale.R G) q17 q49 q50)
     have q53 := fun (q15 : q18 = q10) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q51 q15
     have q55 := @Cash.Proof.cLeaf (Scale.R G) q17 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q56 := @Cash.Proof.cLeaf (Scale.R G) q17 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q57 := @Cash.Proof.cLeaf (Scale.R G) q17 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q58 := @Cash.Proof.cLeaf (Scale.R G) q17 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q59 := Cash.Proof.both _ _ _ _ _ _ _ q57 q58 (@Cash.Proof.azl (Scale.R G) q17 Cash.Proof.z)
     have q60 := Cash.Proof.both _ _ _ _ _ _ _ q59 q56 (@Cash.Proof.azl (Scale.R G) q17 Cash.Proof.z)
     have q61 := Cash.Proof.both _ _ _ _ _ _ _ q55 q60 (@Cash.Proof.azl (Scale.R G) q17 Cash.Proof.z)
     have q62 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q44 q61) q47 (@Cash.Proof.aj _ _ _ q50)
     have q64 := fun (q54 : q18 = -q10) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q62 q54
     have q65 := And.right (@Cash.Rules.abs_rule (Scale.R G) q17 q10)
     let q67 := q5 - q9
     let q68 := |q67|
     have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ q5 q9 q28 q48 _ (Cash.Proof.powDouble _ _ _ _ q22 q24) (@Cash.Proof.normNeg _ _ q9 q39 q48 (Cash.Proof.powDouble _ _ _ _ q33 q35) q41) (@Cash.Proof.ajs _ _ q28 q48))
       (@Cash.Proof.both _ _ q48 q28 q39 _ _ _ _ q55 q57 (@Cash.Proof.azl (Scale.R G) q17 Cash.Proof.z))
     let q70 := Cash.Proof.pre q68 1 Cash.Proof.eps
     let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q70
     let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
     have q73 := @Cash.Proof.aj (Scale.R G) q17 q39 (Cash.Proof.node q71 q72)
     have q74 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q17 q71 q72) q73
     have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q17 q68) q69 q74
     have q76 := @And.right (0 ≤ |q67|) (q67 ≤ |q67| ∧ -q67 ≤ |q67| ∧ (|q67| = q67 ∨ |q67| = -q67)) (@Cash.Rules.abs_rule (Scale.R G) q17 q67)
     have q77 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q75 (And.left q76)
     have q78 := @Cash.Proof.epsL (Scale.R G) q17 (Cash.Proof.pre q13 1 Cash.Proof.eps)
     have q79 := Cash.Proof.mLeaf _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q78 rfl
     have q80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R G) q17 40) (@Cash.Proof.normAtom (Scale.R G) q17 q13) q79
     have q81 := @Cash.Proof.epsL (Scale.R G) q17 (Cash.Proof.pre q14 1 Cash.Proof.eps)
     have q82 := Cash.Proof.mLeaf _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) (Cash.Proof.preL q13 _ _ _ 1 q81) rfl
     have q83 := Cash.Proof.normMul _ _ _ _ _ q80 (@Cash.Proof.normAtom (Scale.R G) q17 q14) q82
     have q84 := @Cash.Proof.normAtom (Scale.R G) q17 (Obj.mass (Obj.fine V))
     have q85 := @Cash.Proof.epsL (Scale.R G) q17 (Cash.Proof.pre (Obj.mass (Obj.fine V)) 1 Cash.Proof.eps)
     have q86 := Cash.Proof.preL q13 _ _ _ 1 (Cash.Proof.preL q14 _ _ _ 1 q85)
     have q87 := Cash.Proof.mLeaf _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q86 (@Eq.refl Bool true)
     have q88 := @Cash.Proof.cLeaf (Scale.R G) q17 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q70
     have q90 := @Cash.Proof.normNeg (Scale.R G) _ q68 q71 q89 (@Cash.Proof.normAtom (Scale.R G) q17 q68) q88
     let q91 := Cash.Proof.pre q13 1 (Cash.Proof.pre q14 1 (Cash.Proof.pre (Obj.mass (Obj.fine V)) 1 Cash.Proof.eps))
     let q92 := Cash.Proof.leaf ⟨40, 0, 0⟩ q91
     have q93 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q83 q84 q87) q90 (@Cash.Proof.ajs (Scale.R G) q17 q92 q89)
     have q94 := shake_tail sy sx (@And.right _ _ cy) (@And.right _ _ cx) d s z w
     have q95 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q93 q94
     let q96 := q3 - q7
     let q97 := |q96|
     have q98 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub _ _ q3 q7 q26 _ _ (Cash.Proof.powDouble _ _ _ _ q19 q21) (@Cash.Proof.normNeg _ _ q7 q37 _ (Cash.Proof.powDouble _ _ _ _ q30 q32) q42) (@Cash.Proof.ajs _ _ q26 _))
       (@Cash.Proof.both _ _ _ q26 q37 _ _ _ _ q58 q56 (@Cash.Proof.azl (Scale.R G) q17 Cash.Proof.z))
     let q99 := Cash.Proof.pre q97 1 Cash.Proof.eps
     let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
     let q101 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
     have q102 := @Cash.Proof.ajs (Scale.R G) q17 q100 (Cash.Proof.node q37 q101)
     have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q17 q97) q98 q102
     have q104 := @And.right (0 ≤ |q96|) (q96 ≤ |q96| ∧ -q96 ≤ |q96| ∧ (|q96| = q96 ∨ |q96| = -q96)) (@Cash.Rules.abs_rule (Scale.R G) q17 q96)
     have q105 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q103 (And.left q104)
     have q106 := Cash.Proof.hadd _ _ _ _ _ q95 q105 (@Cash.Proof.both _ _ q89 q92 _ q100 _ _ _ (@Cash.Proof.right0 _ _ q37 q101 q89 _ _ (@Cash.Proof.aj _ _ q89 q37) (@Cash.Proof.aj _ _ _ q101)) (@Cash.Proof.aj _ _ q92 q100)
       (@Cash.Proof.aj _ _ _ _))
     have q107 := @Cash.Proof.cLeaf (Scale.R G) q17 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q108 := @Cash.Proof.right1 (Scale.R G) _ q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) q37 Cash.Proof.z q28 q42 (@Cash.Proof.azr (Scale.R G) q17 q28)
     have q109 := Cash.Proof.left1 _ _ _ _ _ q108 (@Cash.Proof.aj (Scale.R G) q17 q89 q28)
     let q110 := Cash.Proof.node q89 q28
     have q111 := Cash.Proof.both _ _ _ _ _ _ _ q109 q107 (@Cash.Proof.azr (Scale.R G) q17 q110)
     let q112 := Cash.Proof.node q48 q110
     have q113 := @Cash.Proof.right1 (Scale.R G) _ q48 (Cash.Proof.node (Cash.Proof.node q28 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)) q26) (Cash.Proof.node (Cash.Proof.node q89 q37) q101) q110 q112 q111 (@Cash.Proof.aj (Scale.R G) q17 q48 q110)
     let q114 := Cash.Proof.node q50 q100
     have q115 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q17 q100 q50) (@Cash.Proof.aj (Scale.R G) q17 q92 q114)
     have q116 := @Cash.Proof.aj (Scale.R G) q17 q112 (Cash.Proof.node q92 q114)
     have q118 := Cash.Proof.mLeaf _ _ _ (⟨80, 0, 0⟩) (⟨1, 0, 0⟩) (⟨80, 0, 0⟩) q78 rfl
     have q119 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R G) q17 80) (@Cash.Proof.normAtom (Scale.R G) q17 q13) q118
     have q120 := Cash.Proof.mLeaf _ _ _ (⟨80, 0, 0⟩) (⟨1, 0, 0⟩) (⟨80, 0, 0⟩) (Cash.Proof.preL q13 _ _ _ 1 q81) rfl
     have q121 := Cash.Proof.normMul _ _ _ _ _ q119 (@Cash.Proof.normAtom (Scale.R G) q17 q14) q120
     have q122 := Cash.Proof.mLeaf _ _ _ (⟨80, 0, 0⟩) (⟨1, 0, 0⟩) (⟨80, 0, 0⟩) q86 rfl
     have q123 := @Cash.Proof.cLeaf (Scale.R G) q17 q91 (⟨80, 0, 0⟩) (⟨0, 80, 0⟩) rfl
     have q124 := @Cash.Proof.normNeg (Scale.R G) _ (80 * q13 * q14 * Obj.mass (Obj.fine V)) (Cash.Proof.leaf ⟨80, 0, 0⟩ q91) (Cash.Proof.leaf ⟨0, 80, 0⟩ q91) (Cash.Proof.normMul _ _ _ _ _ q121 q84 q122) q123
     have q125 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q17 q11) q124 (@Cash.Proof.ajs _ _ _ _)
     have q127 := shake_tail sx sy (@And.right _ _ cx) (@And.right _ _ cy) d s z w
     have q128 := @Cash.Proof.cLeaf (Scale.R G) q17 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q129 := Cash.Proof.leaf ⟨0, 1, 0⟩ q99
     have q130 := @Cash.Proof.normNeg (Scale.R G) _ q97 q100 q129 (@Cash.Proof.normAtom (Scale.R G) q17 q97) q128
     have q131 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q83 q84 q87) q130 (@Cash.Proof.aj (Scale.R G) q17 q92 q129)
     have q132 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q131 q127
     have q133 := @Cash.Proof.aLeaf (Scale.R G) q17 q91 (⟨0, 80, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
     let q134 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
     have q135 := @Cash.Proof.aj (Scale.R G) q17 (Cash.Proof.leaf ⟨0, 40, 0⟩ q91) (Cash.Proof.node q134 q129)
     have q136 := Cash.Proof.both _ _ _ _ _ _ _ q133 (@Cash.Proof.aj (Scale.R G) q17 q134 q129) q135
     have q137 := @Cash.Proof.cLeaf (Scale.R G) q17 q91 (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
     have q138 := @Cash.Proof.cLeaf (Scale.R G) q17 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q139 := @Cash.Proof.both (Scale.R G) _ q50 q100 q134 q129 Cash.Proof.z Cash.Proof.z Cash.Proof.z q138 q128 (@Cash.Proof.azl (Scale.R G) q17 Cash.Proof.z)
     have q140 := @Cash.Proof.both (Scale.R G) _ q92 q114 (Cash.Proof.leaf ⟨0, 40, 0⟩ q91) (Cash.Proof.node q134 q129) Cash.Proof.z Cash.Proof.z Cash.Proof.z q137 q139 (@Cash.Proof.azl (Scale.R G) q17 Cash.Proof.z)
     have q141 := Cash.Proof.left1 _ _ _ _ _ q140 (@Cash.Proof.azr (Scale.R G) q17 q112)
     have q146 := @Cash.Proof.cLeaf (Scale.R G) q17 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q147 := Cash.Proof.both _ _ _ _ _ _ _ q41 q146 (@Cash.Proof.azl (Scale.R G) q17 Cash.Proof.z)
     have q148 := @Cash.Proof.normNeg (Scale.R G) _ (-q67) (Cash.Proof.node q39 q72) (Cash.Proof.node q48 q28) q69 q147
     have q149 := @Cash.Proof.aj (Scale.R G) q17 q48 (Cash.Proof.node q71 q28)
     have q150 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q17 q71 q28) q149
     have q151 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q17 q68) q148 q150
     have q152 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q151 (And.left (And.right q76))
     have q153 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q97 _ q100 _ _ (@Cash.Proof.normAtom (Scale.R G) q17 q97) (@Cash.Proof.normNeg _ _ _ _ _ q98 (@Cash.Proof.both _ _ q37 q101 _ q26 _ _ _ q42 q107
       (@Cash.Proof.azl (Scale.R G) q17 Cash.Proof.z))) (@Cash.Proof.ajs _ _ q100 _)) (And.left (And.right q104))
     have q154 := Cash.Proof.hadd _ _ _ _ _ q95 q153 (@Cash.Proof.both _ _ q89 q92 _ q100 _ _ _ (@Cash.Proof.right0 _ _ _ q26 q89 _ _ (@Cash.Proof.aj _ _ q89 _) (@Cash.Proof.aj _ _ _ q26)) (@Cash.Proof.aj _ _ q92 q100)
       (@Cash.Proof.aj _ _ _ _))
     have q155 := @Cash.Proof.right1 (Scale.R G) _ q72 q37 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) Cash.Proof.z q72 q58 (@Cash.Proof.azr (Scale.R G) q17 q72)
     have q156 := Cash.Proof.left1 _ _ _ _ _ q155 (@Cash.Proof.aj (Scale.R G) q17 q89 q72)
     let q157 := Cash.Proof.node q89 q72
     have q158 := Cash.Proof.both _ _ _ _ _ _ _ q156 q56 (@Cash.Proof.azr (Scale.R G) q17 q157)
     have q159 := @Cash.Proof.right1 (Scale.R G) _ q39 (Cash.Proof.node (Cash.Proof.node q72 q37) q101) (Cash.Proof.node (Cash.Proof.node q89 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)) q26) q157 (Cash.Proof.node q39 q157) q158 (@Cash.Proof.aj
       (Scale.R G) q17 q39 q157)
     have q160 := Cash.Proof.both _ _ _ _ _ _ _ q159 q115 (@Cash.Proof.aj _ _ _ _)
     have q166 := fun (q1 : ¬q11 ≤ 80 * q13 * q14 * Obj.mass (Obj.fine V)) => have q126 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q125 (@Cash.Proof.negLE _ _ q11 _ q1) :); have q144 := (fun (q66 : Cash.Proof.Holds Cash.Proof.Kind.eq
       (Cash.Proof.node q49 q50)) => have q117 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q106 q66 (Cash.Proof.both _ _ _ _ _ _ _ q113 q115 q116) :); have q142 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q117
       (Cash.Proof.hadd _ _ _ _ _ q126 q132 q136) q141 :); have q143 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q77 q142 (@Cash.Proof.both _ _ q39 _ q48 q110 _ _ _ q41 (@Cash.Proof.both _ _ q71 q72 q89 q28 _ _ _ q88
       (@Cash.Proof.cLeaf _ _ q27 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Scale.R G) q17 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q17 Cash.Proof.z)) :); (Cash.Proof.hfalse q143 :) :); have q164 := (fun
       (q145 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node (Cash.Proof.node q39 (Cash.Proof.node (Cash.Proof.node q72 q37) q101)) q50)) => have q161 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q154 q145 q160 :);
       have q162 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q161 (Cash.Proof.hadd _ _ _ _ _ q126 q132 q136) (@Cash.Proof.left1 _ _ _ _ _ _ _ q140 (@Cash.Proof.azr _ _ _)) :);
       have q163 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q152 q162 (@Cash.Proof.both _ _ q48 _ q39 q157 _ _ _ q55 (@Cash.Proof.both _ _ q71 q28 q89 q72 _ _ _ q88 q57 (@Cash.Proof.azl (Scale.R G) q17 Cash.Proof.z)) (@Cash.Proof.azl
       (Scale.R G) q17 Cash.Proof.z)) :); (Cash.Proof.hfalse q163 :) :); (Or.elim (Or.imp q53 q64 (And.right (And.right q65))) q144 q164 :)
     exact Classical.byContradiction q166)

set_option maxHeartbeats 4000000 in
/-- Lane-averaged statistic through accuracy unaffected. -/
theorem shake_avg (pos : 0 < V.dim)
    {X Y X' Y' : Track p → V.Flag}
    (cx : ∀ l, Close (X l) (X' l)) (cy : ∀ l, Close (Y l) (Y' l))
    {a b : G.R} (al : |a| ≤ G.res certRadius) (eb : |a-b| ≤ G.res step) (k)
    (lx : Legal X) (ly : Legal Y)
    (mx : Legal X') (my : Legal Y') :
    ((ravg fun l => hear k a (X l) (Y l))/V.dim).val =ₐ[accuracy.v]
      ((ravg fun l => hear k b (X' l) (Y' l))/V.dim).val := by
  have h : |(ravg fun l => hear k a (X l) (Y l))/V.dim -
      (ravg fun l => hear k b (X' l) (Y' l))/V.dim| ≤
      80 * G.res certRadius * G.res step := by
    rw [← sub_div,abs_div,abs_of_pos pos,div_le_iff₀ pos,abs_le]
    constructor
    · (suffices q0 : ∀ (i : NSA.Obj.El (Track p)), @LE.le (Scale.R G) _ (@Neg.neg (Scale.R G) _ (@HMul.hMul (Scale.R G) (Scale.R G) (Scale.R G) (@instHMul
         (Scale.R G) Field.toSemifield.toDivisionSemiring.toGroupWithZero.toMulZeroOneClass.toMulZeroClass.toMul) (80 * Scale.res G certRadius * Scale.res G step) (dim V))) (hear k a (X i) (Y i) - hear k b (X' i) (Y' i)) from (by
          rename_i qi1
          set_option backward.isDefEq.respectTransparency false in
          let q1 := Track p
          have q2 := @instHFiniteArr _ _ (Concert.finite p) (@instHFiniteFixedOfFinite _ Bool.instFinite)
          have q3 := @instHFiniteProdObj _ _ q2 (@instHFiniteFixedOfFinite _ Bool.instFinite)
          have q4 := @instHFiniteArr _ _ (instHFiniteHFin lanes) q3
          have q5 := @lane_nonempty p.I lanes
          let q6 := HDist.measure (HDist.unif q1)
          have q7 := @HMeasure.slim_of_testable _ q6 (instTestableTrack p)
          have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 78)
          have q9 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q7) (-(80 * Scale.res G certRadius * Scale.res G step * dim V)) rfl
          have q17 := fun (q10 : Probe) (q11 : NSA.Obj.El q10.obj → NSA.Obj.El q1) (q12 : Plot q11) => have q13 := (@legal_auto _ _ _ (@Obj.instAllLegal G qi1 C) V q10 :); have q14 := (Plot.app (Plot.app (@legal_hear G qi1 C q10) q13)
            (@legal_auto _ _ _ (NSA.instAllLegalEl Bit) k q10) :); have q15 := (Plot.app q14 (@legal_auto _ _ _ (Scale.instAllLegalR G) a q10) :); (Plot.app (Plot.app q15 (Plot.app (lx q10) q12)) (Plot.app (ly q10) q12) :)
          have q18 := @legal_fun (NSA.Obj.El q1) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q1) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => hear k a (X i)
            (Y i)) q17
          have q19 := @instModMassMeasure q1 G (HDist.unif q1)
          have q20 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q1) ravg (instSummatorRElReval q6) (fun i => hear k a (X i) (Y i)) q18
          have q28 := fun (q21 : Probe) (q22 : NSA.Obj.El q21.obj → NSA.Obj.El q1) (q23 : Plot q22) => have q24 := (@legal_auto _ _ _ (@Obj.instAllLegal G qi1 C) V q21 :); have q25 := (Plot.app (Plot.app (@legal_hear G qi1 C q21) q24)
            (@legal_auto _ _ _ (NSA.instAllLegalEl Bit) k q21) :); have q26 := (Plot.app q25 (@legal_auto _ _ _ (Scale.instAllLegalR G) b q21) :); (Plot.app (Plot.app q26 (Plot.app (mx q21) q23)) (Plot.app (my q21) q23) :)
          have q29 := @legal_fun (NSA.Obj.El q1) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q1) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => hear k b (X' i)
            (Y' i)) q28
          have q30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q1) ravg (instSummatorRElReval q6) (fun i => hear k b (X' i) (Y' i)) q29
          have q31 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q7 q19 _ (@instSupportSupp q1 q6)
          have q32 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q9 (Sums.sub _ q20 q30) True.intro q0)); intro l; exact (abs_le.mp (shake (cx l) (cy l) al eb k)).1
    · (suffices q0 : ∀ (i : NSA.Obj.El (Track p)), @LE.le (Scale.R G) _ (hear k a (X i) (Y i) - hear k b (X' i) (Y' i)) (@HMul.hMul (Scale.R G) (Scale.R G) (Scale.R G) (@instHMul
         (Scale.R G) Field.toSemifield.toDivisionSemiring.toGroupWithZero.toMulZeroOneClass.toMulZeroClass.toMul) (80 * Scale.res G certRadius * Scale.res G step) (dim V)) from (by
          rename_i qi1
          set_option backward.isDefEq.respectTransparency false in
          let q3 := Track p
          have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G qi1 C) V q1 :); have q6 := (Plot.app (Plot.app (@legal_hear G qi1 C q1) q5)
            (@legal_auto _ _ _ (NSA.instAllLegalEl Bit) k q1) :); have q7 := (Plot.app q6 (@legal_auto _ _ _ (Scale.instAllLegalR G) a q1) :); (Plot.app (Plot.app q7 (Plot.app (lx q1) q4)) (Plot.app (ly q1) q4) :)
          have q10 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => hear k a (X i)
            (Y i)) q9
          have q11 := @instHFiniteArr _ _ (Concert.finite p) (@instHFiniteFixedOfFinite _ Bool.instFinite)
          have q12 := @instHFiniteProdObj _ _ q11 (@instHFiniteFixedOfFinite _ Bool.instFinite)
          have q13 := @instHFiniteArr _ _ (instHFiniteHFin lanes) q12
          have q14 := @lane_nonempty p.I lanes
          let q15 := HDist.measure (HDist.unif q3)
          have q16 := @HMeasure.slim_of_testable _ q15 (instTestableTrack p)
          have q17 := @instModMassMeasure q3 G (HDist.unif q3)
          have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q15) (fun i => hear k a (X i) (Y i)) q10
          have q26 := fun (q19 : Probe) (q20 : NSA.Obj.El q19.obj → NSA.Obj.El q3) (q21 : Plot q20) => have q22 := (@legal_auto _ _ _ (@Obj.instAllLegal G qi1 C) V q19 :); have q23 := (Plot.app (Plot.app (@legal_hear G qi1 C q19) q22)
            (@legal_auto _ _ _ (NSA.instAllLegalEl Bit) k q19) :); have q24 := (Plot.app q23 (@legal_auto _ _ _ (Scale.instAllLegalR G) b q19) :); (Plot.app (Plot.app q24 (Plot.app (mx q19) q21)) (Plot.app (my q19) q21) :)
          have q27 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => hear k b (X' i)
            (Y' i)) q26
          have q28 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q15) (fun i => hear k b (X' i) (Y' i)) q27
          have q29 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q16 q17 _ (@instSupportSupp q3 q15)
          have q30 := @Scale.instIsStrictOrderedRingR G
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.sub _ q18 q28) (@Display.probability _ _ _ _ _ _
            (@instDisplayRElRexpectOfNat q3 G _ q16) _ rfl) True.intro q0)); intro l; exact (abs_le.mp (shake (cx l) (cy l) al eb k)).2
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @instHFiniteArr _ _ (Concert.finite p) (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q3 := @instHFiniteProdObj _ _ q2 (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q4 := @instHFiniteArr _ _ (instHFiniteHFin lanes) q3
   have q5 := @lane_nonempty p.I lanes
   let q6 := (ravg fun l => hear k a (X l) (Y l)) / dim V
   let q7 := Scale.R.val q6
   let q8 := (ravg fun l => hear k b (X' l) (Y' l)) / dim V
   let q9 := Scale.R.val q8
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 78)
   let q13 := Scale.R.val (Scale.res G certRadius)
   let q14 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 80) q13
   let q15 := certRadius - q13
   let q16 := Q 508000000
   let q17 := Scale.R.val (Scale.res G step)
   let q18 := step - q17
   let q19 := Q 508500000
   let q20 := q19⁻¹
   let q21 := Tropic.Step.one q11
   let q22 := Tropic.Step.cost q11 q19
   let q23 := Slack 600000000
   let q24 := q7 - q9
   let q25 := Tropic.Step.zero q11
   let q26 := |Scale.R.val (q6 - q8)|
   let q27 := Tropic.Op.sub q11 q26 q24
   let q28 := Scale.R.val (80 * Scale.res G certRadius) * q17
   let q29 := Tropic.Op.sub q11 q26 q28
   let q30 := Tropic.Step.cost q11 (Scale.v accuracy)
   let q31 := Q 503000000
   have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q33 : (Tropic.Basis q11) := { base := 483, env := Tropic.fork q11 12 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q14) (Tropic.fork q11 1 (fun h => q13) fun h => q15)) (Tropic.fork q11 3 (fun h => q16)
                                       (Tropic.fork q11 4 (fun h => q18) fun h => q17))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q20) (Tropic.fork q11 7 (fun h => q21) fun h => q19)) (Tropic.fork q11 10 (Tropic.fork q11 9 (fun h =>
                                       q22) fun h => Q 509999999) (Tropic.fork q11 11 (fun h => Tropic.Step.cost q11 (Q 509999999)) fun h => q23)))) (Tropic.fork q11 19 (Tropic.fork q11 15 (Tropic.fork q11 13 (fun h =>
     Tropic.Op.neg q11 q24) (Tropic.fork q11 14 (fun h => q24) fun h => q25)) (Tropic.fork q11 17 (Tropic.fork q11 16 (fun h => q27) fun h => q26) (Tropic.fork q11 18 (fun h => Tropic.Op.sub q11 q26 (Tropic.Op.neg q11 q24)) fun h => q29)))
     (Tropic.fork q11 22 (Tropic.fork q11 20 (fun h => q28) (Tropic.fork q11 21 (fun h => q30) fun h => Scale.v accuracy)) (Tropic.fork q11 24 (Tropic.fork q11 23 (fun h => Tropic.Step.cost q11 q16) fun h => q31) (Tropic.fork q11 25
     (fun h => 2) fun h => Tropic.Op.sub q11 2 (Scale.v accuracy))))) }
   have q34 := Tropic.Op.scaleMul q11 80 q13 q14 1 80 rfl (Tropic.Op.castRow q11 80)
   have q35 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q33 0 q14 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 1 q13 483 rfl rfl) _ _ q34
   have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 1 q13 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) (Tropic.Op.subRow q11 q16 q13)
   have q37 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzTimes _ _ _ q36 80)
   have q42 := fun (q40 : Tropic.Good q11 false false q31) => @Iff.mp (0 < q31) (¬Tropic.Good q11 true true q31) (Tropic.Op.ltNot q11 q25 q31) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q11 q31 true q40)
   have q43 := Tropic.Step.cmp_link q11 (Scale.v accuracy) q31 q21 (@And.right _ _ (@QS_cmp _)) q42
   have q46 := Tropic.spot_intro q11 q33 22 (Scale.v accuracy) 483 rfl rfl
   let q48 := Tropic.Step.two q11
   have q49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl)
   have q50 := Tropic.Mag.ofUnit _ _ q48 _ (Tropic.Mag.negUnit _ _ _ q49)
   have q53 := fun (q51 : Tropic.Good q11 false false q30) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q51)
   have q57 := @Iff.mp _ (¬Tropic.Cmp q11 q48 q31 q21) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q58 := Tropic.checked q11 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 7)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 483 24))))) 483 rfl rfl
   have q60 := fun (q47 : Tropic.Cmp q11 q48 q30 q21) => have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 21 q30 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) q47 q53 (Tropic.Mag.rootMark q11 q48) :);
     have q55 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q33 21 q30 483 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q50 _ q54) (@Tropic.checked q11 q33 _ 483 rfl rfl) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q11 q33 24 q31 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) (@And.right _ _ (@QS_cmp _)) q42 q55 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _
     (Tropic.spot_intro q11 q33 24 q31 483 rfl rfl) q57 q43 _ q56 q58 :); (Tropic.Mag.finish _ _ q59 :)
   let q61 := Tropic.Mag.join q11 q16 q31
   have q62 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q11 q33 21 q30 483 rfl rfl) _ _ q46 (Tropic.Step.cost_ub _ _ q60) q53 (Tropic.Mag.twoMark q11 q61)
   have q64 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzPlus q11 q33 _ (@Tropic.Lin.rscale q11 q33 _ _ (@Tropic.spot_intro q11 q33 25 _ 483 rfl rfl) q21 _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) 1 2
     (@Tropic.Op.castRow q11 2)) _ (@Tropic.Lin.radd q11 q33 _ _ (@Tropic.spot_intro q11 q33 26 _ 483 rfl rfl) _ _ q46 _ _ (@Tropic.spot_intro q11 q33 25 _ 483 rfl rfl) (@Tropic.Op.subRow q11 _ _)))
   have q65 := Tropic.spot_intro q11 q33 26 (Tropic.Op.sub q11 2 (Scale.v accuracy)) 483 rfl rfl
   have q66 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 2 (Scale.v accuracy))) (Tropic.Op.leSub q11 2 (Scale.v accuracy)) (Scale.two_le (QS 503000000))
   have q69 := fun (q63 : ¬Tropic.Promo q11 true q21 (Scale.v accuracy)) => have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 22))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q46 q63) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 483 26))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q65 q66) :); (Tropic.Lin.finish q11 q33 true q21 true (Tropic.Pack.spot (Nat.pow 483 7)) (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 483 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                             (Tropic.Pack.spot (Nat.pow 483 7)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 26)) (Tropic.Pack.spot
                                                                                             (Nat.pow 483 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 483 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 26))))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q67) 1
                                                                                             (@Tropic.checked q11 q33 _ 483 rfl rfl) (Tropic.Step.pos_one q11) :)
   have q70 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69)
   have q71 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q11 q61)
   have q72 := Tropic.Mag.weak _ _ _ _ _ _ q46 _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q48 _ _ q70 q43) q71
   have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q33 _ _ (@Tropic.Mag.negUnit q11 q33 _ (@Tropic.Mag.ofOne q11 q33 _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q62 _ q72)
   have q74 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q33 21 q30 483 rfl rfl) _ q73 (@Tropic.checked q11 q33 _ 483 rfl rfl)
   have q76 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 508000000 rfl
   have q77 := @Iff.mp _ (¬Tropic.Cmp q11 q31 q16 q21) (@Iff.refl _) (Q_gap q76)
   have q83 := @Nat.le_of_ble_eq_true (Nat.succ 508000000) 508500000 rfl
   have q84 := @Iff.mp _ (¬Tropic.Cmp q11 q16 q19 q21) (@Iff.refl _) (Q_gap q83)
   have q85 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q33 8 q19 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 6 q20 483 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q84)
   have q86 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q85)
   have q87 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q49
   have q88 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q11 q33 9 q22 483 rfl rfl)
   have q90 := Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.negUnit _ _ _ q49)
   have q93 := fun (q91 : Tropic.Good q11 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q91)
   have q97 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q11 q33 8 q19 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 9 q22 483 rfl rfl) (Tropic.Step.cost_lb q11 q19) (Tropic.Step.cmp_z _ _ _ _ q84) (Tropic.Mag.twoMark q11 q16)
   have q98 := Tropic.Mag.ofUnit _ _ q16 _ q49
   have q101 := fun (q89 : Tropic.Cmp q11 q48 q22 q21) => have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 9 q22 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) q89 q93 (Tropic.Mag.twoMark q11 q16) :);
     have q95 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q33 9 q22 483 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q90 _ q94) (@Tropic.checked q11 q33 _ 483 rfl rfl) :); have q96 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q11 q33 9 q22 483 rfl rfl) q95 :); have q99 := (Tropic.Mag.plus _ _ _ _ q96 _ q97 :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _
     (Tropic.spot_intro q11 q33 8 q19 483 rfl rfl) q84 q43 _ (Tropic.Mag.plus _ _ _ _ q98 _ q99) (@Tropic.checked q11 q33 _ 483 rfl rfl) :); (Tropic.Mag.finish _ _ q100 :)
   have q102 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q11 q33 9 q22 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 8 q19 483 rfl rfl) (Tropic.Step.cost_ub _ _ q101) q93 (Tropic.Mag.twoMark q11 (Scale.v G))
   have q103 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q87 _ q86) _ (Tropic.Mag.plus _ _ _ _ q88 _ q102)
   have q105 := fun (q82 : ¬Tropic.Cmp q11 (Scale.v G) q20 q21) => have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 6 q20 483 rfl rfl) q82 q43 _ q103
     (@Tropic.checked q11 q33 _ 483 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :)
   have q106 := Tropic.Op.impApp _ _ (@Scale.res_approx G step) (Classical.byContradiction q105)
   have q107 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v G) q21 q18) (@Iff.refl _) q106
   have q110 := fun (q108 : Tropic.Good q11 false false q20) => Tropic.Step.cmp_z _ _ _ _ q84 (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q19 q20 rfl _ _) q108)
   have q112 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Scale.v G) q19) (Q 509999999))
   have q113 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q112)
   have q114 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q11 q33 9 q22 483 rfl rfl) q113
   have q118 := Tropic.spot_intro q11 q33 10 (Q 509999999) 483 rfl rfl
   have q119 := @Nat.le_of_ble_eq_true (Nat.succ 508500000) 509999999 rfl
   have q120 := @Iff.mp _ (¬Tropic.Cmp q11 q19 (Q 509999999) q21) (@Iff.refl _) (Q_gap q119)
   have q121 := Tropic.spot_intro q11 q33 11 (Tropic.Step.cost q11 (Q 509999999)) 483 rfl rfl
   have q122 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Scale.v G) q19) (Q 509999999))
   have q123 := Tropic.Mag.weak _ _ _ q48 _ _ q118 _ _ q121 (Tropic.Step.cost_lb q11 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q120) q122
   have q124 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 q33 _ _ _ (@Tropic.spot_intro q11 q33 11 _ 483 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ _ q112)) _ q123
   have q125 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q33 _ _ q49) _ q124
   have q126 := Tropic.checked q11 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 7)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 10))))))) 483 rfl rfl
   have q127 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _ q118 q120 q43 _ q125 q126
   have q128 := @Iff.mp _ (¬Tropic.Cmp q11 (Q 509999999) q23 q21) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
   have q131 := fun (q129 : Tropic.Good q11 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q11 true true q23) (Tropic.Op.ltNot q11 q25 q23) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q11 q23 true q129)
   have q132 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 12 q23 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) (@tall _ qi1) q131 (@Tropic.Mag.leftMark q11 _ _ q19 (Tropic.Mag.leftMark _ _ _ _ q112))
   have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 12 q23 483 rfl rfl) q128 q43 _ q132 (@Tropic.checked q11 q33 _ 483 rfl rfl)
   have q135 := fun (q81 : Tropic.Promo q11 true q20 q18) => have q111 := (Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q81) q110 :); have q115 := (Tropic.Mag.plus _ _ _ _ q114 _ (@Tropic.Mag.plus q11 q33 _ _
     (@Tropic.Mag.weak q11 q33 _ q48 q19 _ (Tropic.spot_intro q11 q33 8 q19 483 rfl rfl) q22 _ (Tropic.spot_intro q11 q33 9 q22 483 rfl rfl) (Tropic.Step.cost_lb q11 q19) (Tropic.Step.cmp_z _ _ _ _ q84) (@Tropic.Mag.twoMark q11 _)) _
     (@Tropic.Mag.weak q11 q33 _ q48 q20 _ (Tropic.spot_intro q11 q33 6 q20 483 rfl rfl) q18 _ (Tropic.spot_intro q11 q33 4 q18 483 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q81) q110 (@Tropic.Mag.twoMark q11 _))) :);
     have q116 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q33 _ _ (@Tropic.Mag.ofUnit q11 q33 _ _ (Tropic.Mag.negUnit _ _ _ q49)) _ (@Tropic.Mag.ofUnit q11 q33 _ _ q85)) _ q115 :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q33 4 q18 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) q107 q111 _ q116 (@Tropic.checked q11 q33 _ 483 rfl rfl) :); have q134 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q117 q127) q133 :); (Tropic.Mag.finish _ _ q134 :)
   have q136 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q33 4 q18 483 rfl rfl) q135
   have q141 := fun (q139 : Tropic.Good q11 true true q20) => @Iff.mp (0 < q19) (¬Tropic.Good q11 true true q19) (Tropic.Op.ltNot q11 q25 q19) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q19 q20 rfl _ _) q139)
   have q143 := fun (q79 : ¬Tropic.Promo q11 true q20 q17) => have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q33 5 q17 483 rfl rfl) q79 :); have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 483 5))) q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 4))) q136 :); have q138 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q33 _ q20 _ (@Tropic.Lin.radd q11 q33 q18 _
     (@Tropic.spot_intro q11 q33 4 q18 483 rfl rfl) q17 _ (Tropic.spot_intro q11 q33 5 q17 483 rfl rfl) q20 _ (Tropic.spot_intro q11 q33 6 q20 483 rfl rfl) (@Tropic.Op.subRow q11 q20 q17))) _ q137 :);
     (Tropic.Lin.finish q11 q33 true q20 true (Tropic.Pack.spot (Nat.pow 483 6)) (Tropic.spot_intro q11 q33 6 q20 483 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 4)) (Tropic.Pack.spot
        (Nat.pow 483 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 4))))) q138 0
        (@Tropic.checked q11 q33 _ 483 rfl rfl) q141 :)
   have q144 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q143)
   have q149 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q33 q61 _ (Tropic.Mag.negUnit _ _ _ q85)) _ (@Tropic.Mag.plus q11 q33 q61 _ (@Tropic.Mag.marked q11 q33 q61 q16 _ (@Tropic.spot_intro q11 q33 23 _ 483 rfl rfl)
     (@Tropic.Mag.leftMark q11 q61 q16 q31 (Tropic.Mag.rootMark q11 q61))) _ (@Tropic.Mag.weak q11 q33 q61 q48 q16 _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) _ _ (@Tropic.spot_intro q11 q33 23 _ 483 rfl rfl)
     (@Tropic.Step.cost_lb q11 q16) (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q11 q61)))
   have q151 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q11 q33 _ (@Tropic.Lin.radd q11 q33 q18 _ (Tropic.spot_intro q11 q33 4 q18 483 rfl rfl) q17 _ (Tropic.spot_intro q11 q33 5 q17 483 rfl rfl) q20 _
     (Tropic.spot_intro q11 q33 6 q20 483 rfl rfl) (@Tropic.Op.subRow q11 q20 q17)))
   have q158 := fun (q153 : Tropic.Promo q11 false q17 q18) => have q154 := (Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q153) (Tropic.Step.cmp_link _ q48 _ _ q144 q110) :); have q155 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q11 q33 _ _ (@Tropic.Mag.ofUnit q11 q33 _ _ (Tropic.Mag.negUnit _ _ _ q49)) _ (@Tropic.Mag.plus q11 q33 _ _ (@Tropic.Mag.ofUnit q11 q33 _ _ q85) _ q114)) _ (@Tropic.Mag.plus q11 q33 _ _
     (@Tropic.Mag.weak q11 q33 _ q48 q19 _ (Tropic.spot_intro q11 q33 8 q19 483 rfl rfl) q22 _ (Tropic.spot_intro q11 q33 9 q22 483 rfl rfl) (Tropic.Step.cost_lb q11 q19) (Tropic.Step.cmp_z _ _ _ _ q84) q122) _ (@Tropic.Mag.plus q11 q33 _ _
     (@Tropic.Mag.weak q11 q33 _ q48 q20 _ (Tropic.spot_intro q11 q33 6 q20 483 rfl rfl) q17 _ (Tropic.spot_intro q11 q33 5 q17 483 rfl rfl) q144 q110 q122) _ (@Tropic.Mag.weak q11 q33 _ q48 q17 _
     (Tropic.spot_intro q11 q33 5 q17 483 rfl rfl) q18 _ (Tropic.spot_intro q11 q33 4 q18 483 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q153) (Tropic.Step.cmp_link _ q48 _ _ q144 q110) q122))) :); have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q33 4 q18 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) q107 q154 _ q155 (@Tropic.checked q11 q33 _ 483 rfl rfl) :); have q157 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q156 q127) q133 :); (Tropic.Mag.finish _ _ q157 :)
   have q159 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q33 4 q18 483 rfl rfl) q158
   have q161 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q143)
   have q163 := fun (q150 : ¬Tropic.Cmp q11 q48 q17 q20) => have q152 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q33 6 q20 483 rfl rfl) q150 :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 483 6))) q152 (Tropic.Pack.spot (Nat.pow 483 4)) q159 :); (Tropic.Lin.finish q11 q33 true q17 true (Tropic.Pack.spot (Nat.pow 483 5)) (Tropic.spot_intro q11 q33 5 q17 483 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 4)) (Tropic.Pack.spot (Nat.pow 483 5))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 483 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 6))) (Tropic.Pack.spot (Nat.pow 483 4))))
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q151 _ q160) 0 (@Tropic.checked q11 q33 _ 483 rfl rfl) q161 :)
   have q164 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 5 q17 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 6 q20 483 rfl rfl) (Classical.byContradiction q163) (Tropic.Step.cmp_link _ q48 _ _ q144 q110)
     (Tropic.Mag.twoMark q11 q61)
   have q166 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q33 19 q29 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 20 q28 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 17 q26 483 rfl rfl) (Tropic.Op.subRow q11 q26 q28)
   have q167 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q33 _ (@Tropic.Lin.radd q11 q33 q27 _ (@Tropic.spot_intro q11 q33 16 q27 483 rfl rfl) q24 _ (Tropic.spot_intro q11 q33 14 q24 483 rfl rfl) q26 _
     (@Tropic.spot_intro q11 q33 17 q26 483 rfl rfl) (@Tropic.Op.subRow q11 q26 q24))) _ q166
   have q172 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q33 _ _ (@Tropic.spot_intro q11 q33 13 _ 483 rfl rfl) q24 _ (Tropic.spot_intro q11 q33 14 q24 483 rfl rfl) q25 _ (@Tropic.spot_intro q11 q33 15 q25 483 rfl rfl)
     (@Tropic.Op.negRow q11 q24)) _ (@Tropic.Lin.rzNeg q11 q33 _ (@Tropic.Lin.radd q11 q33 q27 _ (Tropic.spot_intro q11 q33 16 q27 483 rfl rfl) q24 _ (Tropic.spot_intro q11 q33 14 q24 483 rfl rfl) q26 _
     (Tropic.spot_intro q11 q33 17 q26 483 rfl rfl) (@Tropic.Op.subRow q11 q26 q24)))
   have q173 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q33 _ (@Tropic.Lin.radd q11 q33 _ _ (@Tropic.spot_intro q11 q33 18 _ 483 rfl rfl) _ _ (@Tropic.spot_intro q11 q33 13 _ 483 rfl rfl) q26 _
     (Tropic.spot_intro q11 q33 17 q26 483 rfl rfl) (@Tropic.Op.subRow q11 q26 _))) _ (@Tropic.Lin.rzTimes q11 q33 _ q166 2)
   have q174 := Tropic.Lin.ofZero _ _ true q27 _ (Tropic.Lin.rzPlus _ _ _ q172 _ q173)
   have q175 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q25)
   have q176 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q11 q33 15 q25 483 rfl rfl) q175
   have q177 := Tropic.Lin.plus _ _ _ _ _ q174 (Tropic.Pack.spot (Nat.pow 483 15)) q176
   have q180 := Tropic.Op.leSub q11 q26 q28
   have q181 := Iff.mp (@RTrop.le G _ _) h
   have q182 := (Iff.mp q180 (by exact_mod_cast q181) : (Tropic.Good q11 true true q29))
   have q183 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q11 q33 19 q29 483 rfl rfl) q182
   have q184 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 19))) q183 2
   have q185 := Tropic.Lin.ofGood _ _ true q27 false _ _ (@Tropic.spot_intro q11 q33 18 _ 483 rfl rfl) (@Tropic.Op.maxY q11 q24 _)
   have q195 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzPlus q11 q33 _ (@Tropic.Lin.rzNeg q11 q33 _ q35) _ (@Tropic.Lin.rzTimes q11 q33 _ (@Tropic.Lin.rzNeg q11 q33 _ q36) 80))
   have q201 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q49) _ (@Tropic.Mag.plus q11 q33 q61 _ (@Tropic.Mag.marked q11 q33 q61 q16 _ (@Tropic.spot_intro q11 q33 23 _ 483 rfl rfl) (@Tropic.Mag.leftMark q11 q61 q16 q31
     (Tropic.Mag.rootMark q11 q61))) _ (@Tropic.Mag.weak q11 q33 q61 q48 q16 _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) _ _ (@Tropic.spot_intro q11 q33 23 _ 483 rfl rfl) (@Tropic.Step.cost_lb q11 q16) (Tropic.Step.cmp_z _ _ _ _ q77)
     (Tropic.Mag.twoMark q11 q61)))
   have q202 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) q77 q43 _ q201 (@Tropic.checked q11 q33 _ 483 rfl rfl)
   have q218 := fun (q216 : ¬Tropic.Good q11 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q11 true true q16) (Tropic.Op.ltNot q11 q25 q16) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q216)
   have q219 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) (Classical.byContradiction q218)
   have q228 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q16 q19) (Q 509999999)) (Scale.v G))
   have q229 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q228)
   have q230 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q11 q33 9 q22 483 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q229)
   have q231 := Tropic.Mag.plus _ _ _ _ q230 _ (@Tropic.Mag.weak q11 q33 _ q48 q19 _ (Tropic.spot_intro q11 q33 8 q19 483 rfl rfl) q22 _ (Tropic.spot_intro q11 q33 9 q22 483 rfl rfl) (Tropic.Step.cost_lb q11 q19)
     (Tropic.Step.cmp_z _ _ _ _ q84) (@Tropic.Mag.twoMark q11 _))
   have q232 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q33 _ _ q49) _ q231
   have q233 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 8 q19 483 rfl rfl) q84 q43 _ q232 (@Tropic.checked q11 q33 _ 483 rfl rfl)
   have q234 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q33 _ _ q49) _ (@Tropic.Mag.plus q11 q33 _ _ (@Tropic.Mag.marked q11 q33 _ _ _ q121 (@Tropic.Mag.rightMark q11 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q228))) _
     (@Tropic.Mag.weak q11 q33 _ q48 _ _ q118 _ _ q121 (Tropic.Step.cost_lb q11 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q120) (@Tropic.Mag.twoMark q11 _)))
   have q235 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _ q118 q120 q43 _ q234 q126
   have q236 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q233 q235) (@Tropic.Mag.forceOut q11 q33 _ _ q21 _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) q23 _ (Tropic.spot_intro q11 q33 12 q23 483 rfl rfl) q128 q43 _
     (@Tropic.Mag.weak q11 q33 _ _ q23 _ (Tropic.spot_intro q11 q33 12 q23 483 rfl rfl) q21 _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) (@tall _ qi1) q131 (@Tropic.Mag.rightMark q11 _ _ _ q228)) (@Tropic.checked q11 q33 _ 483 rfl rfl))
   have q237 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q33 _ _ q49) _ (@Tropic.Mag.plus q11 q33 _ _ (@Tropic.Mag.marked q11 q33 _ q16 _ (@Tropic.spot_intro q11 q33 23 _ 483 rfl rfl) (@Tropic.Mag.leftMark q11 _ q16 q19 q229)) _
     (@Tropic.Mag.weak q11 q33 _ q48 q16 _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) _ _ (@Tropic.spot_intro q11 q33 23 _ 483 rfl rfl) (@Tropic.Step.cost_lb q11 q16) (Tropic.Step.cmp_z _ _ _ _ q77) (@Tropic.Mag.twoMark q11 _)))
   have q240 := fun (q227 : ¬Tropic.Cmp q11 (Scale.v G) q16 q21) => have q238 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) q227 q43 _ q237
     (@Tropic.checked q11 q33 _ 483 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q236 q238) :)
   have q241 := Tropic.Op.impApp _ _ (@Scale.res_approx G certRadius) (Classical.byContradiction q240)
   have q242 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v G) q21 q15) (@Iff.refl _) q241
   have q248 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q43
   have q251 := fun (q246 : Tropic.Promo q11 true q16 q15) => have q247 := (Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q246) (Tropic.Step.cmp_z _ _ _ _ q77) :); have q249 := (Tropic.Mag.weak _ _ _ q48 _ _
     (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q246) (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q11 (Scale.v G)) :);
     have q250 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) q242 q247 _ (Tropic.Mag.plus _ _ _ _ q248 _ q249) (@Tropic.checked q11 q33 _ 483 rfl rfl) :);
     (Tropic.Mag.finish _ _ q250 :)
   have q252 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) q251
   have q256 := fun (q244 : ¬Tropic.Promo q11 true q16 q13) => have q245 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q33 1 q13 483 rfl rfl) q244 :); have q253 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 483 1))) q245 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 2))) q252 :); have q254 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q33 _ q16 _ q36) _ q253 :);
     (Tropic.Lin.finish q11 q33 true q16 true (Tropic.Pack.spot (Nat.pow 483 3)) (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 2)) (Tropic.Pack.spot
        (Nat.pow 483 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 2))))) q254 0
        (@Tropic.checked q11 q33 _ 483 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q25 q16) (@And.left _ _ (@Q_large _))) :)
   have q257 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q256)
   have q262 := Tropic.checked q11 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 2)) (Tropic.Pack.spot (Nat.pow 483 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 483 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 3))) (Tropic.Pack.spot (Nat.pow 483 2)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 483 1))) 1))) 483 rfl rfl
   have q266 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q256)
   have q267 := Tropic.Step.cmp_link _ q48 _ _ q266 (Tropic.Step.cmp_z _ _ _ _ q77)
   have q269 := fun (q226 : ¬Tropic.Cmp q11 q48 q13 q16) => have q258 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) q226 :); have q264 := (fun (q243 : ¬Tropic.Promo q11 false q13 q15) =>
     have q259 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) q243 :); have q260 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 3))) q258 (Tropic.Pack.spot
     (Nat.pow 483 2)) q259 :); have q261 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q33 _ q13 _ (@Tropic.Lin.rzNeg q11 q33 _ q36)) _ q260 :); (Tropic.Lin.finish q11 q33 true q13 true (Tropic.Pack.spot (Nat.pow 483 1))
     (Tropic.spot_intro q11 q33 1 q13 483 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 2)) (Tropic.Pack.spot (Nat.pow 483 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 483 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 3))) (Tropic.Pack.spot (Nat.pow 483 2)))) q261 0 q262 q257 :) :); have q265 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q264) :);
     have q268 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) q242 (Tropic.Step.cmp_link _ q48 _ _ q265 q267) _ (@Tropic.Mag.plus q11 q33 _ _
     (@Tropic.Mag.strong q11 q33 _ q31 q21 _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) q16 _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) q77 q43) _ (@Tropic.Mag.plus q11 q33 _ _ (@Tropic.Mag.strong q11 q33 _ q48 q16 _
     (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) q13 _ (Tropic.spot_intro q11 q33 1 q13 483 rfl rfl) q226 (Tropic.Step.cmp_z _ _ _ _ q77)) _ (@Tropic.Mag.weak q11 q33 _ q48 q13 _ (Tropic.spot_intro q11 q33 1 q13 483 rfl rfl) q15 _
     (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) q265 q267 (Tropic.Mag.twoMark q11 (Scale.v G))))) (@Tropic.checked q11 q33 _ 483 rfl rfl) :); (Tropic.Mag.finish _ _ q268 :)
   have q270 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 1 q13 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) (Classical.byContradiction q269) q267 (Tropic.Mag.twoMark q11 q61)
   have q300 := Tropic.checked q11 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 2)) (Tropic.Pack.spot (Nat.pow 483 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 3))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 1))) (Tropic.Pack.spot (Nat.pow 483 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 483 2)) 1))) 483 rfl rfl
   have q320 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q33 _ (@Tropic.Lin.radd q11 q33 q27 _ (Tropic.spot_intro q11 q33 16 q27 483 rfl rfl) q24 _ (Tropic.spot_intro q11 q33 14 q24 483 rfl rfl) q26 _
     (Tropic.spot_intro q11 q33 17 q26 483 rfl rfl) (@Tropic.Op.subRow q11 q26 q24))) _ (@Tropic.Lin.rzNeg q11 q33 _ (@Tropic.Lin.radd q11 q33 _ _ (@Tropic.spot_intro q11 q33 18 _ 483 rfl rfl) _ _
     (@Tropic.spot_intro q11 q33 13 _ 483 rfl rfl) q26 _ (Tropic.spot_intro q11 q33 17 q26 483 rfl rfl) (@Tropic.Op.subRow q11 q26 _)))
   have q321 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q33 _ _ (@Tropic.spot_intro q11 q33 13 _ 483 rfl rfl) q24 _ (Tropic.spot_intro q11 q33 14 q24 483 rfl rfl) q25 _ (Tropic.spot_intro q11 q33 15 q25 483 rfl rfl)
     (@Tropic.Op.negRow q11 q24)) _ q320
   have q322 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q11 q33 15 q25 483 rfl rfl) q175
   have q323 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q321) (Tropic.Pack.spot (Nat.pow 483 15)) q322
   have q324 := Tropic.Lin.ofGood _ _ true q26 false _ _ (Tropic.spot_intro q11 q33 16 q27 483 rfl rfl) (@Tropic.Op.maxX q11 q24 _)
   have q325 := Tropic.Lin.ofGood _ _ true q26 false _ _ (@Tropic.spot_intro q11 q33 18 _ 483 rfl rfl) (@Tropic.Op.maxY q11 q24 _)
   have q326 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 483 16)) q324 (Tropic.Pack.spot (Nat.pow 483 18)) q325
   have q328 := fun (q319 : ¬Tropic.Good q11 true false q26) => Tropic.Lin.finish q11 q33 true q26 false (Tropic.Pack.spot (Nat.pow 483 17)) (Tropic.spot_intro q11 q33 17 q26 483 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 13)) (Tropic.Pack.spot (Nat.pow 483 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 15)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 16)) (Tropic.Pack.spot (Nat.pow 483 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 483 18)) (Tropic.Pack.spot (Nat.pow 483 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 17))))))) (Tropic.Pack.spot (Nat.pow 483 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 16))
     (Tropic.Pack.spot (Nat.pow 483 18)))) (Tropic.Lin.plus _ _ _ _ _ q323 _ q326) 1 (@Tropic.checked q11 q33 _ 483 rfl rfl) q319
   have q329 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q11 q33 17 q26 483 rfl rfl) (Classical.byContradiction q328)
   have q365 := Tropic.checked q11 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 483 7)) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 0))
     (Tropic.Pack.spot (Nat.pow 483 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 20)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 8)) (Tropic.Pack.spot (Nat.pow 483 6))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 23))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 14))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 2))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 20)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 483 19))))))))) 483 rfl rfl
   have q372 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 2))) q252 80
   have q376 := fun (q1 : ¬AlmostEq (Scale.v accuracy) q7 q9) => have q45 := (fun (q44 : ¬Tropic.Cmp q11 (Scale.v accuracy) q21 q24) => q1 (@Iff.mpr _ _ (@Iff.refl _) q44) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 14 q24 483 rfl rfl) (Classical.byContradiction q45) q43 q74 :); have q169 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q43 :);
     have q370 := (fun (q38 : Tropic.Promo q11 true q16 q14) => have q78 := (Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q38) (Tropic.Step.cmp_z _ _ _ _ q77) :); have q145 := (Tropic.Step.prod_nz q11 q14 q17 q28 rfl q78
     (Tropic.Step.cmp_link _ q48 _ _ q144 q110) :); have q146 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q33 0 q14 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 5 q17 483 rfl rfl) _ _
     (Tropic.spot_intro q11 q33 20 q28 483 rfl rfl) rfl q145 :); have q147 := (Tropic.Mag.plus _ _ _ _ q75 _ (Tropic.Mag.ofUnit _ _ q61 _ q146) :); have q148 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 q33 _ _
     (@Tropic.Mag.ofUnit q11 q33 _ _ (@Tropic.Mag.ofOne q11 q33 _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl))) 2) _ q147 :); have q197 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q146) _ (@Tropic.Mag.plus q11 q33 q61 _
     (@Tropic.Mag.ofUnit q11 q33 q61 _ (Tropic.Mag.negUnit _ _ _ q85)) _ (@Tropic.Mag.marked q11 q33 q61 q16 _ (@Tropic.spot_intro q11 q33 23 _ 483 rfl rfl) (@Tropic.Mag.leftMark q11 q61 q16 q31 (Tropic.Mag.rootMark q11 q61)))) :);
     have q198 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q33 q61 _ (@Tropic.Mag.times q11 q33 q61 _ (@Tropic.Mag.ofUnit q11 q33 q61 _ q49) 2) _ q75) _ q197 :); have q368 := (fun (q39 : ¬Tropic.Good q11 true true q14) =>
     have q275 := (fun (q168 : Tropic.Cmp q11 q48 q24 q27) => have q170 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 14 q24 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 16 q27 483 rfl rfl) q168 q169
     (Tropic.Mag.twoMark q11 q61) :); have q189 := (fun (q187 : Tropic.Good q11 true true q27) => have q188 := (Tropic.Step.sign_zero _ q27 (@Tropic.Op.maxX q11 q24 _) q187 :); (Tropic.Step.cmp_link _ _ _ _ q168 q169 q188 :) :);
     have q191 := (fun (q171 : ¬Tropic.Cmp q11 q48 q27 q28) => have q178 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q33 20 q28 483 rfl rfl) q171 :); have q179 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 483 20))) q178 2 :); have q186 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 483 18)) q185 _ (Tropic.Lin.plus _ _ _ _ _ q179 _ q184) :); (Tropic.Lin.finish q11 q33 true q27 true (Tropic.Pack.spot
     (Nat.pow 483 16)) (Tropic.spot_intro q11 q33 16 q27 483 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 13)) (Tropic.Pack.spot
     (Nat.pow 483 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 16)) (Tropic.Pack.spot (Nat.pow 483 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 483 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 18)) (Tropic.Pack.spot (Nat.pow 483 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 483 17))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 19)) (Tropic.Pack.spot (Nat.pow 483 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 17)))) 2))) (Tropic.Pack.spot
     (Nat.pow 483 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 18)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 20))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 483 19))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q177 _ q186) 0 (@Tropic.checked q11 q33 _ 483 rfl rfl) q189 :) :); have q192 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 16 q27 483 rfl rfl) _ _
     (Tropic.spot_intro q11 q33 20 q28 483 rfl rfl) (Classical.byContradiction q191) (Tropic.Step.cmp_link _ _ _ _ q168 q169) (Tropic.Mag.twoMark q11 q61) :); have q193 := (Tropic.Mag.plus _ _ _ _ q164 _
     (Tropic.Mag.plus _ _ _ _ q170 _ q192) :); have q204 := (fun (q196 : Tropic.Cmp q11 q48 q14 q16) => have q199 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q33 q61 _ (@Tropic.Mag.weak q11 q33 q61 q48 q16 _
     (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) _ _ (@Tropic.spot_intro q11 q33 23 _ 483 rfl rfl) (@Tropic.Step.cost_lb q11 q16) (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q11 q61)) _ q164) _
     (@Tropic.Mag.plus q11 q33 q61 _ q170 _ (@Tropic.Mag.plus q11 q33 q61 _ q192 _ (@Tropic.Mag.weak q11 q33 q61 q48 q14 _ (Tropic.spot_intro q11 q33 0 q14 483 rfl rfl) q16 _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) q196 q78
     (Tropic.Mag.twoMark q11 q61)))) :); have q200 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 8 q19 483 rfl rfl) q84 q43 _ (Tropic.Mag.plus _ _ _ _ q198 _ q199)
     (@Tropic.checked q11 q33 _ 483 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q200 q202) :) :); have q205 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) q204 :);
     have q206 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 3))) q205 80 :); have q211 := (fun (q194 : ¬Tropic.Promo q11 false q14 q15) => have q207 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) q194 :); have q208 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 483 2)) q207 80 :); have q209 := (Tropic.Lin.plus _ _ _ _ _ q195 _ (Tropic.Lin.plus _ _ _ _ _ q206 _ q208) :);
     (Tropic.Lin.finish q11 q33 true q14 true (Tropic.Pack.spot (Nat.pow 483 0)) (Tropic.spot_intro q11 q33 0 q14 483 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 483 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 483 1)) 80)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 2)) (Tropic.Pack.spot
     (Nat.pow 483 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 3))))) 80)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 3))) 80) (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 483 2)) 80))) q209 0 (@Tropic.checked q11 q33 _ 483 rfl rfl) q39 :) :); have q212 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q211) :); have q213 := (Tropic.Mag.weak _ _ _ q48 _ _
     (Tropic.spot_intro q11 q33 0 q14 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) q212 q78 (Tropic.Mag.twoMark q11 q61) :); have q222 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q211) :);
     have q224 := (fun (q214 : ¬Tropic.Cmp q11 q48 q15 q13) => have q215 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q33 1 q13 483 rfl rfl) q214 :); have q220 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 483 1))) q215 (Tropic.Pack.spot (Nat.pow 483 3)) q219 :); have q221 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q33 _ q15 _ q36) _ q220 :); (Tropic.Lin.finish q11 q33 true q15 false
     (Tropic.Pack.spot (Nat.pow 483 2)) (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 2)) (Tropic.Pack.spot (Nat.pow 483 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 483 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 1))) (Tropic.Pack.spot (Nat.pow 483 3)))) q221 0 (@Tropic.checked q11 q33 _ 483 rfl rfl) q222 :) :);
     have q225 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 1 q13 483 rfl rfl) (Classical.byContradiction q224) (Tropic.Step.cmp_link _ q48 _ _ q212 q78)
     (Tropic.Mag.twoMark q11 q61) :); have q271 := (Tropic.Mag.plus _ _ _ _ q213 _ (Tropic.Mag.plus _ _ _ _ q225 _ q270) :); have q272 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q148 _ q149) _
     (Tropic.Mag.plus _ _ _ _ q193 _ q271) :); have q273 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 8 q19 483 rfl rfl) q84 q43 _ q272
     (@Tropic.checked q11 q33 _ 483 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q273 q202) :) :); have q276 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q33 16 q27 483 rfl rfl) q275 :);
     have q277 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q24 _ q167) (Tropic.Pack.spot (Nat.pow 483 16)) q276 :); have q308 := (fun (q278 : Tropic.Cmp q11 q48 q24 q28) => have q285 := (fun
     (q280 : Tropic.Cmp q11 q48 q14 q16) => have q281 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q33 q61 _ (@Tropic.Mag.marked q11 q33 q61 q16 _ (@Tropic.spot_intro q11 q33 23 _ 483 rfl rfl) (@Tropic.Mag.leftMark q11 q61 q16 q31
     (Tropic.Mag.rootMark q11 q61))) _ (@Tropic.Mag.weak q11 q33 q61 q48 q16 _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) _ _ (@Tropic.spot_intro q11 q33 23 _ 483 rfl rfl) (@Tropic.Step.cost_lb q11 q16) (Tropic.Step.cmp_z _ _ _ _ q77)
     (Tropic.Mag.twoMark q11 q61))) _ (@Tropic.Mag.plus q11 q33 q61 _ q164 _ (@Tropic.Mag.plus q11 q33 q61 _ (@Tropic.Mag.weak q11 q33 q61 q48 q24 _ (Tropic.spot_intro q11 q33 14 q24 483 rfl rfl) q28 _
     (Tropic.spot_intro q11 q33 20 q28 483 rfl rfl) q278 q169 (Tropic.Mag.twoMark q11 q61)) _ (@Tropic.Mag.weak q11 q33 q61 q48 q14 _ (Tropic.spot_intro q11 q33 0 q14 483 rfl rfl) q16 _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) q280 q78
     (Tropic.Mag.twoMark q11 q61)))) :); have q282 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q33 q61 _ (@Tropic.Mag.plus q11 q33 q61 _ (@Tropic.Mag.times q11 q33 q61 _ (Tropic.Mag.ofUnit _ _ q61 _ q49) 2) _ q75) _
     (@Tropic.Mag.plus q11 q33 q61 _ (Tropic.Mag.ofUnit _ _ q61 _ q146) _ (@Tropic.Mag.ofUnit q11 q33 q61 _ (Tropic.Mag.negUnit _ _ _ q85)))) _ q281 :); have q283 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 8 q19 483 rfl rfl) q84 q43 _ q282 (@Tropic.checked q11 q33 _ 483 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q283 q202) :) :);
     have q286 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) q285 :); have q287 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 3))) q286 80 :); have q292 := (fun
     (q279 : ¬Tropic.Promo q11 false q14 q15) => have q288 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) q279 :); have q289 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 483 2)) q288 80 :);
     have q290 := (Tropic.Lin.plus _ _ _ _ _ q195 _ (Tropic.Lin.plus _ _ _ _ _ q287 _ q289) :); (Tropic.Lin.finish q11 q33 true q14 true (Tropic.Pack.spot (Nat.pow 483 0)) (Tropic.spot_intro q11 q33 0 q14 483 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 483 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 483 1)) 80)))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 2)) (Tropic.Pack.spot (Nat.pow 483 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 3))))) 80)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 483 3))) 80) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 483 2)) 80))) q290 0 (@Tropic.checked q11 q33 _ 483 rfl rfl) q39 :) :); have q293 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q292) :); have q294 := (Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q11 q33 0 q14 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) q293 q78 (Tropic.Mag.twoMark q11 q61) :);
     have q296 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q292) :); have q302 := (fun (q295 : ¬Tropic.Cmp q11 q48 q15 q13) => have q297 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q11 q33 1 q13 483 rfl rfl) q295 :); have q298 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 1))) q297 (Tropic.Pack.spot (Nat.pow 483 3)) q219 :); have q299 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q11 q33 _ q15 _ q36) _ q298 :); (Tropic.Lin.finish q11 q33 true q15 false (Tropic.Pack.spot (Nat.pow 483 2)) (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 483 2)) (Tropic.Pack.spot (Nat.pow 483 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 1))) (Tropic.Pack.spot
     (Nat.pow 483 3)))) q299 0 q300 q296 :) :); have q303 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 1 q13 483 rfl rfl) (Classical.byContradiction q302)
     (Tropic.Step.cmp_link _ q48 _ _ q293 q78) (Tropic.Mag.twoMark q11 q61) :); have q304 := (Tropic.Mag.plus _ _ _ _ q294 _ (Tropic.Mag.plus _ _ _ _ q303 _ q270) :); have q305 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q33 q61 _
     (@Tropic.Mag.weak q11 q33 q61 q48 q16 _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) _ _ (@Tropic.spot_intro q11 q33 23 _ 483 rfl rfl) (@Tropic.Step.cost_lb q11 q16) (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q11 q61)) _
     (@Tropic.Mag.plus q11 q33 q61 _ q164 _ (@Tropic.Mag.weak q11 q33 q61 q48 q24 _ (Tropic.spot_intro q11 q33 14 q24 483 rfl rfl) q28 _ (Tropic.spot_intro q11 q33 20 q28 483 rfl rfl) q278 q169 (Tropic.Mag.twoMark q11 q61)))) _ q304 :);
     have q306 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 8 q19 483 rfl rfl) q84 q43 _ (Tropic.Mag.plus _ _ _ _ q198 _ q305) (@Tropic.checked q11 q33 _ 483 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q306 q202) :) :); have q309 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q33 20 q28 483 rfl rfl) q308 :); have q313 := (fun
     (q165 : ¬Tropic.Cmp q11 q48 q24 q29) => have q310 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q33 19 q29 483 rfl rfl) q165 :); have q311 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 483 20))) q309 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 19))) q310 :); (Tropic.Lin.finish q11 q33 false q24 true (Tropic.Pack.spot (Nat.pow 483 14)) (Tropic.spot_intro q11 q33 14 q24 483 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 16)) (Tropic.Pack.spot (Nat.pow 483 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 17)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 19)) (Tropic.Pack.spot (Nat.pow 483 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 17))))) (Tropic.Pack.spot (Nat.pow 483 16))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 19))))) (Tropic.Lin.plus _ _ _ _ _ q277 _ q311) 0 (@Tropic.checked q11 q33 _ 483 rfl rfl) q169 :) :);
     have q314 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 14 q24 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 19 q29 483 rfl rfl) (Classical.byContradiction q313) q169 (Tropic.Mag.twoMark q11 q61) :); have q335 := (fun
     (q333 : Tropic.Good q11 true false q29) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q313) q169 (Tropic.Step.sign_zero _ _ q333 q182) :); have q337 := (fun (q318 : ¬Tropic.Cmp q11 q48 q29 q28) =>
     have q330 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q33 20 q28 483 rfl rfl) q318 :); have q331 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 483 17)) q329 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 483 20))) q330 :); have q332 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q33 _ q29 _ q166) _ q331 :); (Tropic.Lin.finish q11 q33 true q29 false (Tropic.Pack.spot (Nat.pow 483 19))
     (Tropic.spot_intro q11 q33 19 q29 483 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 19)) (Tropic.Pack.spot (Nat.pow 483 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 17))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 20))))) q332 0 (@Tropic.checked q11 q33 _ 483 rfl rfl) q335 :) :); have q338 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q313) q169 :); have q339 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 19 q29 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 20 q28 483 rfl rfl) (Classical.byContradiction q337) q338
     (Tropic.Mag.twoMark q11 q61) :); have q344 := (fun (q316 : Tropic.Cmp q11 q48 q14 q16) => have q317 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 0 q14 483 rfl rfl) _ _
     (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) q316 q78 (Tropic.Mag.twoMark q11 q61) :); have q340 := (Tropic.Mag.plus _ _ _ _ q314 _ (Tropic.Mag.plus _ _ _ _ q317 _ q339) :); have q341 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q11 q33 q61 _ (@Tropic.Mag.weak q11 q33 q61 q48 q16 _ (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) _ _ (@Tropic.spot_intro q11 q33 23 _ 483 rfl rfl) (@Tropic.Step.cost_lb q11 q16) (Tropic.Step.cmp_z _ _ _ _ q77)
     (Tropic.Mag.twoMark q11 q61)) _ q164) _ q340 :); have q342 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 8 q19 483 rfl rfl) q84 q43 _
     (Tropic.Mag.plus _ _ _ _ q198 _ q341) (@Tropic.checked q11 q33 _ 483 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q342 q202) :) :); have q345 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q11 q33 3 q16 483 rfl rfl) q344 :); have q346 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 3))) q345 80 :); have q351 := (fun (q315 : ¬Tropic.Promo q11 false q14 q15) =>
     have q347 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) q315 :); have q348 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 483 2)) q347 80 :); have q349 := (Tropic.Lin.plus _ _ _ _ _ q195 _
     (Tropic.Lin.plus _ _ _ _ _ q346 _ q348) :); (Tropic.Lin.finish q11 q33 true q14 true (Tropic.Pack.spot (Nat.pow 483 0)) (Tropic.spot_intro q11 q33 0 q14 483 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 483 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 483 1)) 80)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 483 2)) (Tropic.Pack.spot (Nat.pow 483 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 3))))) 80)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 3))) 80)
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 483 2)) 80))) q349 0 (@Tropic.checked q11 q33 _ 483 rfl rfl) q39 :) :); have q352 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q351) :);
     have q353 := (Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q11 q33 0 q14 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) q352 q78 (Tropic.Mag.twoMark q11 q61) :); have q354 := (Tropic.Mag.plus _ _ _ _ q164 _
     (Tropic.Mag.plus _ _ _ _ q314 _ q353) :); have q356 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q351) :); have q361 := (fun (q355 : ¬Tropic.Cmp q11 q48 q15 q13) => have q357 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q11 q33 1 q13 483 rfl rfl) q355 :); have q358 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 1))) q357 (Tropic.Pack.spot (Nat.pow 483 3)) q219 :); have q359 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q11 q33 _ q15 _ q36) _ q358 :); (Tropic.Lin.finish q11 q33 true q15 false (Tropic.Pack.spot (Nat.pow 483 2)) (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 483 2)) (Tropic.Pack.spot (Nat.pow 483 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 1))) (Tropic.Pack.spot
     (Nat.pow 483 3)))) q359 0 q300 q356 :) :); have q362 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q33 2 q15 483 rfl rfl) _ _ (Tropic.spot_intro q11 q33 1 q13 483 rfl rfl) (Classical.byContradiction q361)
     (Tropic.Step.cmp_link _ q48 _ _ q352 q78) (Tropic.Mag.twoMark q11 q61) :); have q363 := (Tropic.Mag.plus _ _ _ _ q362 _ (@Tropic.Mag.plus q11 q33 q61 _ q270 _ q339) :); have q364 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q148 _ q149) _ (Tropic.Mag.plus _ _ _ _ q354 _ q363) :); have q366 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q33 7 q21 483 rfl rfl) _ _
     (Tropic.spot_intro q11 q33 8 q19 483 rfl rfl) q84 q43 _ q364 q365 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q366 q202) :) :); (Tropic.Step.promo_sign _ _ _ _ q38 (Classical.byContradiction q368) :) :);
     have q371 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q33 0 q14 483 rfl rfl) q370 :); have q373 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 0))) q371 _ q372 :);
     have q374 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q37) _ q373 :);
     (Tropic.Lin.finish q11 q33 true q16 true (Tropic.Pack.spot (Nat.pow 483 3)) (@Tropic.spot_intro _ _ 3 _ 483 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 483 0)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 483 1)) 80))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 483 2)) (Tropic.Pack.spot (Nat.pow 483 1))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 483 3)))) 80)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 0))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 483 2))) 80))) q374 79
        (@Tropic.checked q11 q33 _ 483 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q25 q16) (@And.left _ _ (@Q_large _))) :)
   exact Classical.byContradiction q376)
