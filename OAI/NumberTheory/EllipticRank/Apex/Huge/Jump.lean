-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Huge.Plan

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

open ACT

namespace Target

variable {e} {Z : Sector (I e)} (T : Target e Z)

def cert : Cert (problem e T.fuel Z) where
  G := T.G
  s := spec e
  Key := T.Key
  B := T.B

set_option maxHeartbeats 4000000 in
theorem block (k : T.Key) : (T.B k).Valid (spec e) (e.eps⁻¹ ^ 100) where
  match_edge _ _ _ := rfl
  t_pos := t_pos e
  t_le := show t e ≤ P e by (set_option backward.isDefEq.respectTransparency false in
                             let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             let q4 := e.s
                             let q5 := q4⁻¹
                             let q6 := RankCircuits.Cash.Proof.pre q5 100 RankCircuits.Cash.Proof.eps
                             let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                             let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
                             let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                             let q10 := e.eps
                             let q11 := q10⁻¹
                             let q12 := RankCircuits.Cash.Proof.pre q11 10 RankCircuits.Cash.Proof.eps
                             let q13 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                             let q14 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q13) 1 RankCircuits.Cash.Proof.eps
                             let q15 := RankCircuits.Cash.Proof.node q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
                             have q16 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q7
                             have q17 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q13
                             have q19 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                             have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 5 5 q19) rfl
                             let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 5 RankCircuits.Cash.Proof.eps)
                             have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 4 1 q19) rfl
                             let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 4 RankCircuits.Cash.Proof.eps)
                             have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 2 2 q19) rfl
                             let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 2 RankCircuits.Cash.Proof.eps)
                             have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 1 1 q19) rfl
                             have q31 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q3 q10)
                             let q37 := RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps
                             have q38 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q39 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q10) q38
                             have q40 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
                             have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q39 q40
                             have q43 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q10 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q10)
                               (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (And.right (eps_small e)))
                             have q44 := RankCircuits.Cash.L.negD _ _ 1 q38 (RankCircuits.Cash.L.packD _ _ q43)
                             have q46 := fun (q36 : q10 ≤ 0) => have q42 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q41 q36 :); have q45 := (RankCircuits.Cash.L.intersect _ 5 2
                               (RankCircuits.Cash.L.packD _ _ q42) q44 :); (RankCircuits.Cash.L.botD _ q45 :)
                             have q47 := fun (q30 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 1 RankCircuits.Cash.Proof.eps)) 6) => have q35 := (fun (q32 : 0 < q10⁻¹) =>
                               have q33 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q10 q10 _ _
                               (@RankCircuits.Cash.Proof.normAtom ℝ _ q10) (@RankCircuits.Cash.Proof.normAtom ℝ _ q10) (@RankCircuits.Cash.Proof.normAtom ℝ _ q11)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                               (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q32 :); have q34 := (RankCircuits.Cash.L.intersect _ 1 _
                               (RankCircuits.Cash.L.packD _ _ q33) q30 :); (RankCircuits.Cash.L.botD _ q34 :) :); (Or.elim (And.left (And.right q31)) q35 q46 :)
                             have q49 := fun (q27 : RankCircuits.Cash.L.D q28 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ (RankCircuits.Cash.L.refute _ _ q47) (RankCircuits.Cash.L.refute _ _ q47) q27 rfl
                             have q51 := fun (q24 : RankCircuits.Cash.L.D q25 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q49) (RankCircuits.Cash.L.refute _ _ q49) q24 rfl
                             have q53 := fun (q21 : RankCircuits.Cash.L.D q22 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ _ _ (RankCircuits.Cash.L.refute _ _ q51) (RankCircuits.Cash.L.refute _ _ q47) q21 rfl
                             have q55 := fun (q18 : RankCircuits.Cash.L.D q13 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q53) (RankCircuits.Cash.L.refute _ _ q53) q18 rfl
                             have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 1 q19) rfl
                             have q57 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q5 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5))
                               (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q5 _ _ _ 1 1 q19) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q56
                             have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 3 3 q19) rfl
                             have q59 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q57 q58
                             have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 6 6 q19) rfl
                             have q61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q59 q60
                             have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 12 12 q19) rfl
                             have q63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q61 q62
                             have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 24 1 q19) rfl
                             have q65 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q63 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q64
                             have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 25 25 q19) rfl
                             have q67 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q65 q66
                             have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 50 50 q19) rfl
                             have q69 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q67 q68
                             have q70 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q11 1 _ q28 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q11 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q11)) q29) q26
                             have q71 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q70 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q11) q23
                             have q72 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q71 q20
                             have q73 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q74 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q69 (RankCircuits.Cash.Proof.normNeg _ _ _ q72 q73) (@RankCircuits.Cash.Proof.ajs ℝ _ q7 _)
                             have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q78 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                             have q79 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q76 q77 q78
                             have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q82 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q73 q81 q78
                             have q86 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                             have q87 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                             have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q89 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                             have q90 := RankCircuits.Cash.L.log2Upper _ _ q87 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q88 q89)
                             have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q19 rfl
                             have q92 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q92 rfl
                             have q94 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q91 q93 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q95 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q86 q94 (RankCircuits.Cash.L.packD _ _ q90)
                             have q96 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                               (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q95
                             have q97 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨42750041994928252371413961, 0, 4464249999⟩) rfl
                             have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨42750041994928252371413961, 0, 4464249999⟩) (⟨42750041994928252371413961, 0, 4464249999⟩) q19 rfl
                             have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨42750041994928252371413961, 0, 4464249999⟩) (⟨0, 246701090975659887600, 17856⟩) q92 rfl
                             have q100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q98 q99 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q101 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q96 q97 q100
                             let q103 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 15625 RankCircuits.Cash.Proof.eps)
                             let q104 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q103) 1 RankCircuits.Cash.Proof.eps
                             let q105 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q104
                             let q106 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 15624 RankCircuits.Cash.Proof.eps)
                             let q107 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q106) 1 RankCircuits.Cash.Proof.eps
                             let q108 := RankCircuits.Cash.Proof.pre (Real.log q4) 1 RankCircuits.Cash.Proof.eps
                             let q109 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q108
                             let q110 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q105 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q107)) q109
                             have q111 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q106
                             have q112 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q103
                             have q113 := RankCircuits.Cash.Proof.preB q4 _ _ _ 15624 1 q19
                             have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
                             have q115 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Real.log q4)
                             have q116 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q115
                             let q117 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q107
                             let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q108
                             have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q121 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q120 (@RankCircuits.Cash.Proof.azr ℝ q3 q105)
                             have q122 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q121 q119 (@RankCircuits.Cash.Proof.azr ℝ q3 q105)
                             have q123 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q111 q116 q112 q114 (@RankCircuits.Cash.Proof.aj ℝ q3 q117 q118) q122
                             have q126 := RankCircuits.Cash.Proof.preB q4 _ _ _ 7812 7812 q19
                             have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 rfl
                             let q129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 7812 RankCircuits.Cash.Proof.eps)
                             have q130 := RankCircuits.Cash.Proof.preB q4 _ _ _ 3906 3906 q19
                             have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q130 rfl
                             let q133 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 3906 RankCircuits.Cash.Proof.eps)
                             have q134 := RankCircuits.Cash.Proof.preB q4 _ _ _ 1953 1953 q19
                             have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 rfl
                             let q137 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1953 RankCircuits.Cash.Proof.eps)
                             have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1952 1 q19) rfl
                             let q140 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1952 RankCircuits.Cash.Proof.eps)
                             have q141 := RankCircuits.Cash.Proof.preB q4 _ _ _ 976 976 q19
                             have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q141 rfl
                             let q144 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 976 RankCircuits.Cash.Proof.eps)
                             have q145 := RankCircuits.Cash.Proof.preB q4 _ _ _ 488 488 q19
                             have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q145 rfl
                             let q148 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 488 RankCircuits.Cash.Proof.eps)
                             have q149 := RankCircuits.Cash.Proof.preB q4 _ _ _ 244 244 q19
                             have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q149 rfl
                             let q152 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 244 RankCircuits.Cash.Proof.eps)
                             have q153 := RankCircuits.Cash.Proof.preB q4 _ _ _ 122 122 q19
                             have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q153 rfl
                             let q156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 122 RankCircuits.Cash.Proof.eps)
                             have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 61 61 q19) rfl
                             let q159 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 61 RankCircuits.Cash.Proof.eps)
                             have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 60 1 q19) rfl
                             let q162 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 60 RankCircuits.Cash.Proof.eps)
                             have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 30 30 q19) rfl
                             let q165 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 30 RankCircuits.Cash.Proof.eps)
                             have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 15 15 q19) rfl
                             let q168 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 15 RankCircuits.Cash.Proof.eps)
                             have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 14 1 q19) rfl
                             let q171 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 14 RankCircuits.Cash.Proof.eps)
                             have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 7 7 q19) rfl
                             let q174 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 7 RankCircuits.Cash.Proof.eps)
                             have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 6 1 q19) rfl
                             let q177 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 6 RankCircuits.Cash.Proof.eps)
                             have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 3 3 q19) rfl
                             let q180 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 3 RankCircuits.Cash.Proof.eps)
                             have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 q19) rfl
                             let q183 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 RankCircuits.Cash.Proof.eps)
                             have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q19) rfl
                             have q185 := And.right (And.right (And.right (And.right (eps_small e))))
                             have q186 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4)
                               (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q78) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q185
                             have q188 := fun (q182 : RankCircuits.Cash.L.D q183 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q184 1 1 _ (RankCircuits.Cash.L.packD _ _ q186) (RankCircuits.Cash.L.packD _ _ q186) q182 rfl
                             have q190 := fun (q179 : RankCircuits.Cash.L.D q180 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q181 _ 1 _ (RankCircuits.Cash.L.refute _ _ q188) (RankCircuits.Cash.L.packD _ _ q186) q179 rfl
                             have q192 := fun (q176 : RankCircuits.Cash.L.D q177 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q178 _ _ _ (RankCircuits.Cash.L.refute _ _ q190) (RankCircuits.Cash.L.refute _ _ q190) q176 rfl
                             have q194 := fun (q173 : RankCircuits.Cash.L.D q174 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q175 _ 1 _ (RankCircuits.Cash.L.refute _ _ q192) (RankCircuits.Cash.L.packD _ _ q186) q173 rfl
                             have q196 := fun (q170 : RankCircuits.Cash.L.D q171 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q172 _ _ _ (RankCircuits.Cash.L.refute _ _ q194) (RankCircuits.Cash.L.refute _ _ q194) q170 rfl
                             have q198 := fun (q167 : RankCircuits.Cash.L.D q168 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q169 _ 1 _ (RankCircuits.Cash.L.refute _ _ q196) (RankCircuits.Cash.L.packD _ _ q186) q167 rfl
                             have q200 := fun (q164 : RankCircuits.Cash.L.D q165 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q166 _ _ _ (RankCircuits.Cash.L.refute _ _ q198) (RankCircuits.Cash.L.refute _ _ q198) q164 rfl
                             have q202 := fun (q161 : RankCircuits.Cash.L.D q162 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q163 _ _ _ (RankCircuits.Cash.L.refute _ _ q200) (RankCircuits.Cash.L.refute _ _ q200) q161 rfl
                             have q204 := fun (q158 : RankCircuits.Cash.L.D q159 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q160 _ 1 _ (RankCircuits.Cash.L.refute _ _ q202) (RankCircuits.Cash.L.packD _ _ q186) q158 rfl
                             have q206 := fun (q155 : RankCircuits.Cash.L.D q156 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q157 _ _ _ (RankCircuits.Cash.L.refute _ _ q204) (RankCircuits.Cash.L.refute _ _ q204) q155 rfl
                             have q208 := fun (q151 : RankCircuits.Cash.L.D q152 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q154 _ _ _ (RankCircuits.Cash.L.refute _ _ q206) (RankCircuits.Cash.L.refute _ _ q206) q151 rfl
                             have q210 := fun (q147 : RankCircuits.Cash.L.D q148 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q150 _ _ _ (RankCircuits.Cash.L.refute _ _ q208) (RankCircuits.Cash.L.refute _ _ q208) q147 rfl
                             have q212 := fun (q143 : RankCircuits.Cash.L.D q144 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q146 _ _ _ (RankCircuits.Cash.L.refute _ _ q210) (RankCircuits.Cash.L.refute _ _ q210) q143 rfl
                             have q214 := fun (q139 : RankCircuits.Cash.L.D q140 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q142 _ _ _ (RankCircuits.Cash.L.refute _ _ q212) (RankCircuits.Cash.L.refute _ _ q212) q139 rfl
                             have q216 := fun (q136 : RankCircuits.Cash.L.D q137 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q138 _ 1 _ (RankCircuits.Cash.L.refute _ _ q214) (RankCircuits.Cash.L.packD _ _ q186) q136 rfl
                             have q218 := fun (q132 : RankCircuits.Cash.L.D q133 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q135 _ _ _ (RankCircuits.Cash.L.refute _ _ q216) (RankCircuits.Cash.L.refute _ _ q216) q132 rfl
                             have q220 := fun (q128 : RankCircuits.Cash.L.D q129 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q131 _ _ _ (RankCircuits.Cash.L.refute _ _ q218) (RankCircuits.Cash.L.refute _ _ q218) q128 rfl
                             have q222 := fun (q125 : RankCircuits.Cash.L.D q106 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q127 _ _ _ (RankCircuits.Cash.L.refute _ _ q220) (RankCircuits.Cash.L.refute _ _ q220) q125 rfl
                             have q224 := fun (q124 : RankCircuits.Cash.L.D q103 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q114 _ 1 _ (RankCircuits.Cash.L.refute _ _ q222) (RankCircuits.Cash.L.packD _ _ q186) q124 rfl
                             have q225 := @RankCircuits.Cash.L.weaken ℝ _ q103 1 3 rfl (RankCircuits.Cash.L.refute _ _ q224)
                             have q227 := fun (q102 : RankCircuits.Cash.L.D q110 3) => RankCircuits.Cash.L.orClash _ _ _ _ q123 q225 q102
                             have q228 := @RankCircuits.Cash.L.unpackD ℝ q3 q110 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q227)
                             have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 640, 0⟩) (⟨640, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q108) rfl
                             have q230 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 640, 0⟩) (⟨0, 640, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q104) (@Eq.refl Bool true)
                             have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 640, 0⟩) (⟨640, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q107) rfl
                             let q232 := RankCircuits.Cash.Proof.leaf ⟨0, 640, 0⟩ q104
                             let q233 := RankCircuits.Cash.Proof.leaf ⟨640, 0, 0⟩ q107
                             have q234 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q230 q231 (@RankCircuits.Cash.Proof.aj ℝ q3 q232 q233)
                             let q235 := RankCircuits.Cash.Proof.leaf ⟨640, 0, 0⟩ q108
                             have q236 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q232 q233) q235
                             have q237 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q234 q229 q236
                             have q238 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q101 (RankCircuits.Cash.Proof.heqMul _ _ _ q228 q237) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q235 _ _ _
                               (@RankCircuits.Cash.Proof.right0 ℝ _ q232 q233 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q232) (@RankCircuits.Cash.Proof.aj ℝ _ _ q233)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q235)
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q239 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q148
                             have q240 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q144
                             let q241 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q148) 1 RankCircuits.Cash.Proof.eps
                             have q242 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q241 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q243 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q241 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q244 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q144) 1 RankCircuits.Cash.Proof.eps
                             let q245 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q244
                             have q246 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q243 (@RankCircuits.Cash.Proof.azr ℝ q3 q245)
                             have q247 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q239 q240 q146 q242 q246
                             have q248 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q247)
                             have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240, 0⟩) (⟨0, 10240, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q244) (@Eq.refl Bool true)
                             have q250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 10240, 0⟩) (⟨20480, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q241) (@Eq.refl Bool true)
                             let q251 := RankCircuits.Cash.Proof.leaf ⟨0, 10240, 0⟩ q244
                             let q252 := RankCircuits.Cash.Proof.leaf ⟨20480, 0, 0⟩ q241
                             have q253 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q249 q250 (@RankCircuits.Cash.Proof.aj ℝ q3 q251 q252)
                             have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q19) rfl
                             let q255 := RankCircuits.Cash.Proof.pre (Real.log q5) 1 RankCircuits.Cash.Proof.eps
                             have q256 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q255 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q257 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Real.log q5)
                             have q258 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q257
                             let q259 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2 RankCircuits.Cash.Proof.eps)
                             have q260 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q259
                             have q261 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q255 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q262 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q259) 1 RankCircuits.Cash.Proof.eps
                             let q263 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q262
                             have q264 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q261 (@RankCircuits.Cash.Proof.azr ℝ q3 q263)
                             have q265 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q258 q260 q254 q256 q264
                             have q266 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q265)
                             have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q262) (@Eq.refl Bool true)
                             have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 32, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q255) rfl
                             let q269 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q262
                             have q270 := @RankCircuits.Cash.Proof.aj ℝ q3 q269 (RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q255)
                             have q271 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q267 q268 q270
                             have q272 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q248 q253) (RankCircuits.Cash.Proof.heqMul _ _ _ q266 q271) (@RankCircuits.Cash.Proof.both ℝ _ q251 q252 q269 _ _ _ _
                               (@RankCircuits.Cash.Proof.aj ℝ _ q251 q269) (@RankCircuits.Cash.Proof.aj ℝ _ q252 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q273 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q174
                             have q274 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q171
                             let q275 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q174) 1 RankCircuits.Cash.Proof.eps
                             have q276 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q275 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q277 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q275 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q278 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q171) 1 RankCircuits.Cash.Proof.eps
                             let q279 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q278
                             have q280 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q277 (@RankCircuits.Cash.Proof.azr ℝ q3 q279)
                             have q281 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q273 q274 q172 q276 q280
                             have q282 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q281)
                             have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 655360, 0⟩) (⟨0, 655360, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q278) (@Eq.refl Bool true)
                             have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 655360, 0⟩) (⟨1310720, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q275) (@Eq.refl Bool true)
                             let q285 := RankCircuits.Cash.Proof.leaf ⟨0, 655360, 0⟩ q278
                             let q286 := RankCircuits.Cash.Proof.leaf ⟨1310720, 0, 0⟩ q275
                             have q287 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q283 q284 (@RankCircuits.Cash.Proof.aj ℝ q3 q285 q286)
                             have q288 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q272 (RankCircuits.Cash.Proof.heqMul _ _ _ q282 q287) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                               (@RankCircuits.Cash.Proof.right0 ℝ _ q285 q286 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q285) (@RankCircuits.Cash.Proof.aj ℝ _ _ q286)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q289 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q133
                             have q290 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q129
                             let q291 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q133) 1 RankCircuits.Cash.Proof.eps
                             have q292 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q291 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q293 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q291 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q294 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q129) 1 RankCircuits.Cash.Proof.eps
                             let q295 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q294
                             have q296 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q293 (@RankCircuits.Cash.Proof.azr ℝ q3 q295)
                             have q297 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q289 q290 q131 q292 q296
                             have q298 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q297)
                             have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1280, 0⟩) (⟨0, 1280, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q294) (@Eq.refl Bool true)
                             have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1280, 0⟩) (⟨2560, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q291) (@Eq.refl Bool true)
                             let q301 := RankCircuits.Cash.Proof.leaf ⟨0, 1280, 0⟩ q294
                             let q302 := RankCircuits.Cash.Proof.leaf ⟨2560, 0, 0⟩ q291
                             have q303 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q299 q300 (@RankCircuits.Cash.Proof.aj ℝ q3 q301 q302)
                             let q304 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 25 RankCircuits.Cash.Proof.eps)
                             have q305 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q304
                             let q306 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 50 RankCircuits.Cash.Proof.eps)
                             have q307 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q306
                             let q308 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q304) 1 RankCircuits.Cash.Proof.eps
                             have q309 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q308 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q310 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q308 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q311 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q306) 1 RankCircuits.Cash.Proof.eps
                             let q312 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q311
                             have q313 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q310 (@RankCircuits.Cash.Proof.azr ℝ q3 q312)
                             have q314 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q305 q307 q66 q309 q313
                             have q315 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q314)
                             have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q311) (@Eq.refl Bool true)
                             have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q308) (@Eq.refl Bool true)
                             let q318 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q311
                             have q319 := @RankCircuits.Cash.Proof.aj ℝ q3 q318 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q308)
                             have q320 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q316 q317 q319
                             let q322 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q308
                             let q323 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 24 RankCircuits.Cash.Proof.eps)
                             let q324 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q323) 1 RankCircuits.Cash.Proof.eps
                             let q325 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q322 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q324)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q255)
                             have q326 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q323
                             let q327 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q324
                             let q328 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q255
                             have q329 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q255 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q330 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q324 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q331 := @RankCircuits.Cash.Proof.left1 ℝ _ q322 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q324) q327 RankCircuits.Cash.Proof.z q322 q330 (@RankCircuits.Cash.Proof.azr ℝ q3 q322)
                             have q332 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q331 q329 (@RankCircuits.Cash.Proof.azr ℝ q3 q322)
                             have q333 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q326 q258 q305 q64 (@RankCircuits.Cash.Proof.aj ℝ q3 q327 q328) q332
                             let q337 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 12 RankCircuits.Cash.Proof.eps)
                             let q339 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 6 RankCircuits.Cash.Proof.eps)
                             let q341 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 3 RankCircuits.Cash.Proof.eps)
                             have q344 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q3 q4)
                             let q350 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                             have q351 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q350 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q352 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q351
                             have q353 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q350)
                             have q354 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q352 q353
                             have q357 := fun (q349 : q4 ≤ 0) => have q355 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q354 q349 :); have q356 := (RankCircuits.Cash.L.intersect _ 5 2
                               (RankCircuits.Cash.L.packD _ _ q355) (@RankCircuits.Cash.L.negD ℝ _ _ _ 1 q351 (RankCircuits.Cash.L.packD _ _ q186)) :); (RankCircuits.Cash.L.botD _ q356 :)
                             have q358 := fun (q343 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps)) 6) => have q348 := (fun (q345 : 0 < q4⁻¹) =>
                               have q346 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q4 q4 _ _
                               (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                               (@RankCircuits.Cash.Proof.normZero ℝ q3) q78) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q345 :); have q347 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q346) q343 :);
                               (RankCircuits.Cash.L.botD _ q347 :) :); (Or.elim (And.left (And.right q344)) q348 q357 :)
                             have q360 := fun (q342 : RankCircuits.Cash.L.D q259 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q254 _ _ _ (RankCircuits.Cash.L.refute _ _ q358) (RankCircuits.Cash.L.refute _ _ q358) q342 rfl
                             have q362 := fun (q340 : RankCircuits.Cash.L.D q341 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q56 _ _ _ (RankCircuits.Cash.L.refute _ _ q360) (RankCircuits.Cash.L.refute _ _ q358) q340 rfl
                             have q364 := fun (q338 : RankCircuits.Cash.L.D q339 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q58 _ _ _ (RankCircuits.Cash.L.refute _ _ q362) (RankCircuits.Cash.L.refute _ _ q362) q338 rfl
                             have q366 := fun (q336 : RankCircuits.Cash.L.D q337 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q60 _ _ _ (RankCircuits.Cash.L.refute _ _ q364) (RankCircuits.Cash.L.refute _ _ q364) q336 rfl
                             have q368 := fun (q335 : RankCircuits.Cash.L.D q323 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q62 _ _ _ (RankCircuits.Cash.L.refute _ _ q366) (RankCircuits.Cash.L.refute _ _ q366) q335 rfl
                             have q370 := fun (q334 : RankCircuits.Cash.L.D q304 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q64 _ _ _ (RankCircuits.Cash.L.refute _ _ q368) (RankCircuits.Cash.L.refute _ _ q358) q334 rfl
                             have q371 := @RankCircuits.Cash.L.weaken ℝ _ q304 1 3 rfl (RankCircuits.Cash.L.refute _ _ q370)
                             have q373 := fun (q321 : RankCircuits.Cash.L.D q325 3) => RankCircuits.Cash.L.orClash _ _ _ _ q333 q371 q321
                             have q374 := @RankCircuits.Cash.L.unpackD ℝ q3 q325 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q373)
                             have q375 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q255) rfl
                             have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q308) rfl
                             have q377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q324) (@Eq.refl Bool true)
                             let q378 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q308
                             let q379 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q324
                             have q380 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q376 q377 (@RankCircuits.Cash.Proof.aj ℝ q3 q378 q379)
                             let q381 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q255
                             have q382 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q378 q379) q381
                             have q383 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q380 q375 q382
                             have q384 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q308 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                             have q385 := @RankCircuits.Cash.Proof.left1 ℝ _ q318 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q308) q378 RankCircuits.Cash.Proof.z q318 q384 (@RankCircuits.Cash.Proof.azr ℝ q3 q318)
                             have q386 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q385 (@RankCircuits.Cash.Proof.aj ℝ q3 q318 q379)
                             have q387 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q318 q379) q381
                             have q388 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q386 q387
                             have q389 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q315 q320) (RankCircuits.Cash.Proof.heqMul _ _ _ q374 q383) q388
                             have q390 := RankCircuits.Cash.Proof.preB q4 _ _ _ 31250 31250 q19
                             have q391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q390 rfl
                             have q392 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 31250 RankCircuits.Cash.Proof.eps))
                             have q393 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 62500 RankCircuits.Cash.Proof.eps))
                             let q394 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 31250 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                             have q395 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q394 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q396 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q394 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q397 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 62500 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                             let q398 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q397
                             have q399 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q396 (@RankCircuits.Cash.Proof.azr ℝ q3 q398)
                             have q400 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q392 q393 q391 q395 q399
                             have q401 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q400)
                             have q402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160, 0⟩) (⟨0, 160, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q397) (@Eq.refl Bool true)
                             have q403 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 160, 0⟩) (⟨320, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q394) (@Eq.refl Bool true)
                             let q404 := RankCircuits.Cash.Proof.leaf ⟨0, 160, 0⟩ q397
                             let q405 := RankCircuits.Cash.Proof.leaf ⟨320, 0, 0⟩ q394
                             have q406 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q402 q403 (@RankCircuits.Cash.Proof.aj ℝ q3 q404 q405)
                             have q407 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q389 (RankCircuits.Cash.Proof.heqMul _ _ _ q401 q406) (@RankCircuits.Cash.Proof.both ℝ _ _ q381 q404 q405 _ _ _
                               (@RankCircuits.Cash.Proof.left0 ℝ _ q318 q379 q404 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q318 q404) (@RankCircuits.Cash.Proof.aj ℝ _ _ q379)) (@RankCircuits.Cash.Proof.aj ℝ _ q381 q405)
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q408 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q298 q303) q407 (@RankCircuits.Cash.Proof.both ℝ _ q301 q302 _ _ _ _ _
                               (@RankCircuits.Cash.Proof.right0 ℝ _ _ q379 q301 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q301 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q379)) (@RankCircuits.Cash.Proof.right1 ℝ _ q381 q405 q302 _ _
                               (@RankCircuits.Cash.Proof.ajs ℝ _ q302 q405) (@RankCircuits.Cash.Proof.aj ℝ _ q381 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             let q409 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q251 q269) q285
                             let q410 := RankCircuits.Cash.Proof.node q301 (RankCircuits.Cash.Proof.node q318 q404)
                             let q411 := RankCircuits.Cash.Proof.node q409 q410
                             let q412 := RankCircuits.Cash.Proof.node q286 q379
                             have q413 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q409 q410) (@RankCircuits.Cash.Proof.aj ℝ q3 q286 q379) (@RankCircuits.Cash.Proof.aj ℝ q3 q411 q412)
                             have q414 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q255 (⟨64, 0, 0⟩) (⟨4, 0, 0⟩) (⟨68, 0, 0⟩) rfl
                             let q415 := RankCircuits.Cash.Proof.leaf ⟨68, 0, 0⟩ q255
                             let q416 := RankCircuits.Cash.Proof.node q405 q302
                             have q417 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q414 (@RankCircuits.Cash.Proof.aj ℝ q3 q415 q416)
                             let q418 := RankCircuits.Cash.Proof.node q415 q416
                             have q419 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q417 (@RankCircuits.Cash.Proof.aj ℝ q3 q252 q418)
                             have q420 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q411 q412) (RankCircuits.Cash.Proof.node q252 q418)
                             have q421 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q413 q419 q420
                             have q422 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q288 q408 q421
                             let q423 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨42750041994928252371413961, 0, 4464249999⟩ RankCircuits.Cash.Proof.eps) q232
                             let q424 := RankCircuits.Cash.Proof.node q423 q411
                             let q425 := RankCircuits.Cash.Proof.node q233 q412
                             have q426 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q423 q411) (@RankCircuits.Cash.Proof.aj ℝ q3 q233 q412) (@RankCircuits.Cash.Proof.aj ℝ q3 q424 q425)
                             have q427 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 246701090975659887600, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q252
                             let q428 := RankCircuits.Cash.Proof.node q252 (RankCircuits.Cash.Proof.leaf ⟨0, 246701090975659887600, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q429 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q427 (@RankCircuits.Cash.Proof.aj ℝ q3 q235 q428)
                             let q430 := RankCircuits.Cash.Proof.node q235 q428
                             have q431 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q429 (@RankCircuits.Cash.Proof.aj ℝ q3 q430 q418)
                             have q432 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q424 q425) (RankCircuits.Cash.Proof.node q430 q418)
                             have q433 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q426 q431 q432
                             have q434 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q238 q422 q433
                             have q435 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q165
                             have q436 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q162
                             let q437 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q165) 1 RankCircuits.Cash.Proof.eps
                             have q438 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q437 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q439 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q437 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q440 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q162) 1 RankCircuits.Cash.Proof.eps
                             let q441 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q440
                             have q442 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q439 (@RankCircuits.Cash.Proof.azr ℝ q3 q441)
                             have q443 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q435 q436 q163 q438 q442
                             have q444 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q443)
                             have q445 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 163840, 0⟩) (⟨0, 163840, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q440) (@Eq.refl Bool true)
                             have q446 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 163840, 0⟩) (⟨327680, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q437) (@Eq.refl Bool true)
                             let q447 := RankCircuits.Cash.Proof.leaf ⟨0, 163840, 0⟩ q440
                             let q448 := RankCircuits.Cash.Proof.leaf ⟨327680, 0, 0⟩ q437
                             have q449 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q445 q446 (@RankCircuits.Cash.Proof.aj ℝ q3 q447 q448)
                             have q450 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 17856⟩) rfl
                             have q451 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                             have q452 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                             have q453 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨15625, 0, 0⟩) rfl
                             have q454 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             have q455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q454 rfl
                             have q456 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             have q457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q456 (@Eq.refl Bool true)
                             have q458 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                             have q459 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q460 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q458 q459
                             have q461 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q87 q451 q452 q453 q455 q457 q460 (@Eq.refl Bool true)
                             have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q92 rfl
                             have q463 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             have q464 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q463 (@Eq.refl Bool true)
                             have q465 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q466 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q464 q462 q465
                             have q467 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q450 q466 (RankCircuits.Cash.L.packD _ _ q461)
                             have q468 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q467
                             have q469 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨9999900, 0, 0⟩) rfl
                             have q470 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨9999900, 0, 0⟩) (⟨0, 2487735122400, 17856⟩) q92 rfl
                             have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9999900, 0, 0⟩) (⟨9999900, 0, 0⟩) q463 rfl
                             have q472 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨9999900, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 2487735122400, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                               (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q473 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q471 q470 q472
                             have q474 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q468 q469 q473
                             have q475 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q444 q449) q474 (@RankCircuits.Cash.Proof.both ℝ _ q447 q448 _ _ _ _ _
                               (@RankCircuits.Cash.Proof.aj ℝ _ q447 _) (@RankCircuits.Cash.Proof.ajs ℝ _ q448 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             let q477 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q168) 1 RankCircuits.Cash.Proof.eps
                             let q478 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q279 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q477)) q118
                             have q479 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q168
                             have q480 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q278 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q481 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q477
                             have q482 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q480 (@RankCircuits.Cash.Proof.azl ℝ q3 q481)
                             have q483 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q482 q119 (@RankCircuits.Cash.Proof.azr ℝ q3 q481)
                             have q484 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q274 q116 q479 q169 (@RankCircuits.Cash.Proof.aj ℝ q3 q279 q118) q483
                             have q485 := @RankCircuits.Cash.L.weaken ℝ _ q168 1 3 rfl (RankCircuits.Cash.L.refute _ _ q198)
                             have q486 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q487 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q278 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q488 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q477 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q489 := @RankCircuits.Cash.Proof.both ℝ _ q279 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q477) (RankCircuits.Cash.Proof.leaf
                               ⟨0, 1, 0⟩ q278) q481 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q487 q488 q78
                             have q490 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q489 q486 q78
                             have q492 := fun (q476 : RankCircuits.Cash.L.D q478 3) => RankCircuits.Cash.L.orClash _ _ _ _ q484 q485 (RankCircuits.Cash.L.negD _ _ _ q490 q476)
                             have q493 := @RankCircuits.Cash.L.unpackD ℝ q3 q478 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q492)
                             have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨655360, 0, 0⟩) (⟨655360, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q108) rfl
                             have q495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨655360, 0, 0⟩) (⟨655360, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q278) rfl
                             have q496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨655360, 0, 0⟩) (⟨0, 655360, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q477) rfl
                             let q497 := RankCircuits.Cash.Proof.leaf ⟨655360, 0, 0⟩ q278
                             let q498 := RankCircuits.Cash.Proof.leaf ⟨0, 655360, 0⟩ q477
                             have q499 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q495 q496 (@RankCircuits.Cash.Proof.aj ℝ q3 q497 q498)
                             let q500 := RankCircuits.Cash.Proof.leaf ⟨655360, 0, 0⟩ q108
                             have q501 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q497 q498) q500
                             have q502 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q499 q494 q501
                             have q503 := RankCircuits.Cash.Proof.preB q4 _ _ _ 250000 250000 q19
                             have q504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q503 rfl
                             let q505 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 250000 RankCircuits.Cash.Proof.eps)
                             have q506 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q505
                             let q507 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 500000 RankCircuits.Cash.Proof.eps)
                             have q508 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q507
                             let q509 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q505) 1 RankCircuits.Cash.Proof.eps
                             have q510 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q509 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q511 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q509 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q512 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q507) 1 RankCircuits.Cash.Proof.eps
                             let q513 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q512
                             have q514 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q511 (@RankCircuits.Cash.Proof.azr ℝ q3 q513)
                             have q515 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q506 q508 q504 q510 q514
                             have q516 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q515)
                             have q517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 20, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q512) (@Eq.refl Bool true)
                             have q518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 20, 0⟩) (⟨40, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q509) (@Eq.refl Bool true)
                             let q519 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q512
                             let q520 := RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ q509
                             have q521 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q517 q518 (@RankCircuits.Cash.Proof.aj ℝ q3 q519 q520)
                             have q522 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q180
                             have q523 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q177
                             let q524 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q180) 1 RankCircuits.Cash.Proof.eps
                             have q525 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q524 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q526 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q524 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q527 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q177) 1 RankCircuits.Cash.Proof.eps
                             let q528 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q527
                             have q529 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q526 (@RankCircuits.Cash.Proof.azr ℝ q3 q528)
                             have q530 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q522 q523 q178 q525 q529
                             have q531 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q530)
                             have q532 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1310720, 0⟩) (⟨0, 1310720, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q527) (@Eq.refl Bool true)
                             have q533 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1310720, 0⟩) (⟨2621440, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q524) (@Eq.refl Bool true)
                             let q534 := RankCircuits.Cash.Proof.leaf ⟨0, 1310720, 0⟩ q527
                             let q535 := RankCircuits.Cash.Proof.leaf ⟨2621440, 0, 0⟩ q524
                             have q536 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q532 q533 (@RankCircuits.Cash.Proof.aj ℝ q3 q534 q535)
                             have q537 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q516 q521) (RankCircuits.Cash.Proof.heqMul _ _ _ q531 q536) (@RankCircuits.Cash.Proof.right0 ℝ _ q534 q535 _ _ _
                               (@RankCircuits.Cash.Proof.left0 ℝ _ q519 q520 q534 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q519 q534) (@RankCircuits.Cash.Proof.aj ℝ _ _ q520)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q535))
                             let q538 := RankCircuits.Cash.Proof.node q519 q534
                             let q539 := RankCircuits.Cash.Proof.node q498 q538
                             have q540 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q498 q538) (@RankCircuits.Cash.Proof.aj ℝ q3 q539 q520)
                             let q541 := RankCircuits.Cash.Proof.node q539 q520
                             have q542 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q540 (@RankCircuits.Cash.Proof.aj ℝ q3 q497 q541)
                             let q543 := RankCircuits.Cash.Proof.node q535 q500
                             have q544 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q497 q541) q543
                             have q545 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q542 (@RankCircuits.Cash.Proof.ajs ℝ q3 q500 q535) q544
                             have q546 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q493 q502) q537 q545
                             let q548 := RankCircuits.Cash.Proof.pre (Real.log q10) 1 RankCircuits.Cash.Proof.eps
                             let q549 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q548
                             let q550 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1000000 RankCircuits.Cash.Proof.eps)
                             let q551 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q550) 1 RankCircuits.Cash.Proof.eps
                             have q552 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q550
                             have q553 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q4 2 q183 _ q180 (@RankCircuits.Cash.Proof.powDouble ℝ _ q4 1 _ q183 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _
                               (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4)) q184) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q181) q178
                             have q554 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q553 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q175
                             have q555 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q554 q172
                             have q556 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q555 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q169
                             have q557 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q556 q166
                             have q558 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q557 q163
                             have q559 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q558 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q160
                             have q560 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q559 q157
                             have q561 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q560 q154
                             have q562 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q561 q150
                             have q563 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q562 q146
                             have q564 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q563 q142
                             have q565 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q564 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q138
                             have q566 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q565 q135
                             have q567 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q566 q131
                             have q568 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q567 q127
                             have q569 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q568 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q114
                             have q570 := RankCircuits.Cash.Proof.preB q4 _ _ _ 15625 15625 q19
                             have q571 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q570 rfl
                             have q572 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q569 q571
                             have q573 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q572 q391
                             have q574 := RankCircuits.Cash.Proof.preB q4 _ _ _ 62500 62500 q19
                             have q575 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q574 rfl
                             have q576 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q573 q575
                             have q577 := RankCircuits.Cash.Proof.preB q4 _ _ _ 125000 125000 q19
                             have q578 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q577 rfl
                             have q579 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q576 q578
                             have q580 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q579 q504
                             have q581 := RankCircuits.Cash.Proof.preB q4 _ _ _ 500000 500000 q19
                             have q582 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q581 rfl
                             have q583 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q580 q582
                             have q584 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q583 q39 (@RankCircuits.Cash.Proof.aj ℝ _ q550 _)
                             have q585 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q584 (And.left (eps_small e))
                             have q586 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Real.log q10)
                             have q587 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q10) q586
                             have q588 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q589 := @RankCircuits.Cash.Proof.left1 ℝ _ q550 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q37) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q37) RankCircuits.Cash.Proof.z q550 q588
                               (@RankCircuits.Cash.Proof.azr ℝ q3 q550)
                             have q590 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q548 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q591 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q551
                             have q592 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q590 (@RankCircuits.Cash.Proof.azl ℝ q3 q591)
                             have q593 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q548 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q594 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q551 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q595 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q593 q594 q78
                             have q597 := fun (q547 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q549 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q551)) 1) =>
                               RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q552 q587 q589 q592 _ 1 5 2 (@RankCircuits.Cash.L.topD ℝ q3 q550) (RankCircuits.Cash.L.packD _ _ q43) (RankCircuits.Cash.L.packD _ _ q585)
                               (RankCircuits.Cash.L.negD _ _ _ q595 q547) (@Eq.refl Bool true)
                             have q598 := RankCircuits.Cash.L.negD _ _ _ q595 (RankCircuits.Cash.L.refute _ _ q597)
                             let q599 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q548
                             have q600 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q599 q591) RankCircuits.Cash.Proof.Kind.ge q598
                             have q601 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl
                             have q602 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q548) rfl
                             have q603 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q551) rfl
                             have q604 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q602 q603 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q605 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q600 q601 q604
                             have q606 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                             have q607 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q311 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q608 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q311 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q609 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q311
                             have q610 := @RankCircuits.Cash.Proof.left0 ℝ _ q318 q9 q609 RankCircuits.Cash.Proof.z q9 q608 (@RankCircuits.Cash.Proof.azl ℝ q3 q9)
                             have q611 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q307 q16 q68 q607 q610
                             have q612 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q613 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q608 q612 q78
                             have q614 := RankCircuits.Cash.L.negD _ _ 4 q613 (RankCircuits.Cash.L.packD _ _ q611)
                             have q615 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q311) rfl
                             have q616 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q8) rfl
                             let q617 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q8
                             have q618 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q615 q616 (@RankCircuits.Cash.Proof.aj ℝ q3 q312 q617)
                             have q619 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q606 q618 q614
                             have q620 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q312 q617) RankCircuits.Cash.Proof.Kind.eq q619
                             have q621 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q311) rfl
                             have q622 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q8) rfl
                             let q623 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                             have q624 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q621 q622 (@RankCircuits.Cash.Proof.aj ℝ q3 q609 q623)
                             have q625 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q605 (RankCircuits.Cash.Proof.heqMul _ _ _ q620 q624) (@RankCircuits.Cash.Proof.right1 ℝ _ q609 q623 _ _ _
                               (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q623 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q623) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q609 _))
                             have q626 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q294 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q627 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q294 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q628 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q294) q117 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q294) RankCircuits.Cash.Proof.z q117 q627
                               (@RankCircuits.Cash.Proof.azl ℝ q3 q117)
                             have q629 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q290 q111 q127 q626 q628
                             have q630 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q631 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q627 q630 q78
                             have q632 := RankCircuits.Cash.L.negD _ _ 4 q631 (RankCircuits.Cash.L.packD _ _ q629)
                             have q633 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q294) rfl
                             have q634 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q107) rfl
                             let q635 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q107
                             have q636 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q633 q634 (@RankCircuits.Cash.Proof.aj ℝ q3 q295 q635)
                             have q637 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q606 q636 q632
                             have q638 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q295 q635) RankCircuits.Cash.Proof.Kind.eq q637
                             have q639 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1280, 0, 0⟩) (⟨1280, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q294) rfl
                             have q640 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1280, 0, 0⟩) (⟨0, 640, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q107) rfl
                             let q641 := RankCircuits.Cash.Proof.leaf ⟨1280, 0, 0⟩ q294
                             let q642 := RankCircuits.Cash.Proof.leaf ⟨0, 640, 0⟩ q107
                             have q643 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q639 q640 (@RankCircuits.Cash.Proof.aj ℝ q3 q641 q642)
                             have q644 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q625 (RankCircuits.Cash.Proof.heqMul _ _ _ q638 q643) (@RankCircuits.Cash.Proof.both ℝ _ q609 _ q641 q642 _ _ _
                               (@RankCircuits.Cash.Proof.ajs ℝ _ q609 q641) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q642 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q642) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             let q645 := RankCircuits.Cash.Proof.node q641 q609
                             let q646 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q548) q623
                             let q647 := RankCircuits.Cash.Proof.node q646 q642
                             let q648 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q551
                             let q649 := RankCircuits.Cash.Proof.node q539 q647
                             let q650 := RankCircuits.Cash.Proof.node q520 q648
                             have q651 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q539 q647) (@RankCircuits.Cash.Proof.aj ℝ q3 q520 q648) (@RankCircuits.Cash.Proof.aj ℝ q3 q649 q650)
                             let q652 := RankCircuits.Cash.Proof.node q497 q645
                             let q653 := RankCircuits.Cash.Proof.node q649 q650
                             have q654 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q497 q645) q651 (@RankCircuits.Cash.Proof.aj ℝ q3 q652 q653)
                             have q655 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q652 q653) q543
                             have q656 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q654 q655
                             have q657 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q546 q644 q656
                             let q658 := RankCircuits.Cash.Proof.node q447 (RankCircuits.Cash.Proof.leaf ⟨9999900, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             let q659 := RankCircuits.Cash.Proof.node q658 q649
                             have q660 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q658 q649) (@RankCircuits.Cash.Proof.aj ℝ q3 q659 q650)
                             let q661 := RankCircuits.Cash.Proof.node q659 q650
                             have q662 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q660 (@RankCircuits.Cash.Proof.aj ℝ q3 q652 q661)
                             have q663 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 2487735122400, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q543
                             let q664 := RankCircuits.Cash.Proof.node q543 (RankCircuits.Cash.Proof.leaf ⟨0, 2487735122400, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q665 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q663 (@RankCircuits.Cash.Proof.aj ℝ q3 q664 q448)
                             let q666 := RankCircuits.Cash.Proof.node q664 q448
                             have q667 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q652 q661) q666
                             have q668 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q662 q665 q667
                             have q669 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q475 q657 q668
                             have q670 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q397 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q671 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 125000 RankCircuits.Cash.Proof.eps)
                             have q672 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q671
                             have q673 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q397 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q674 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q671) 1 RankCircuits.Cash.Proof.eps
                             let q675 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q674
                             have q676 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q673 (@RankCircuits.Cash.Proof.azl ℝ q3 q675)
                             have q677 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q393 q672 q575 q670 q676
                             have q678 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q674 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q679 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q673 q678 q78
                             have q680 := RankCircuits.Cash.L.negD _ _ 4 q679 (RankCircuits.Cash.L.packD _ _ q677)
                             have q681 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q397) rfl
                             have q682 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q674) rfl
                             let q683 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q674
                             have q684 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q681 q682 (@RankCircuits.Cash.Proof.aj ℝ q3 q398 q683)
                             have q685 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q606 q684 q680
                             have q686 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q398 q683) RankCircuits.Cash.Proof.Kind.eq q685
                             have q687 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨160, 0, 0⟩) (⟨160, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q397) rfl
                             have q688 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨160, 0, 0⟩) (⟨0, 80, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q674) rfl
                             let q689 := RankCircuits.Cash.Proof.leaf ⟨160, 0, 0⟩ q397
                             let q690 := RankCircuits.Cash.Proof.leaf ⟨0, 80, 0⟩ q674
                             have q691 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q687 q688 (@RankCircuits.Cash.Proof.aj ℝ q3 q689 q690)
                             let q692 := RankCircuits.Cash.Proof.node q609 q689
                             have q693 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q609 q689) (@RankCircuits.Cash.Proof.aj ℝ q3 q641 q692)
                             let q694 := RankCircuits.Cash.Proof.node q641 q692
                             have q695 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q693 (@RankCircuits.Cash.Proof.aj ℝ q3 q497 q694)
                             let q696 := RankCircuits.Cash.Proof.node q659 q690
                             have q697 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q659 q690) (@RankCircuits.Cash.Proof.aj ℝ q3 q696 q650)
                             let q698 := RankCircuits.Cash.Proof.node q497 q694
                             let q699 := RankCircuits.Cash.Proof.node q696 q650
                             have q700 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q695 q697 (@RankCircuits.Cash.Proof.aj ℝ q3 q698 q699)
                             have q701 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q698 q699) q666
                             have q702 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q700 q701
                             have q703 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q669 (RankCircuits.Cash.Proof.heqMul _ _ _ q686 q691) q702
                             have q704 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q159
                             have q705 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q156
                             let q706 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q159) 1 RankCircuits.Cash.Proof.eps
                             have q707 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q706 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q708 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q706 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q709 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q156) 1 RankCircuits.Cash.Proof.eps
                             let q710 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q709
                             have q711 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q708 (@RankCircuits.Cash.Proof.azr ℝ q3 q710)
                             have q712 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q704 q705 q157 q707 q711
                             have q713 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q712)
                             have q714 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 81920, 0⟩) (⟨0, 81920, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q709) (@Eq.refl Bool true)
                             have q715 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 81920, 0⟩) (⟨163840, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q706) (@Eq.refl Bool true)
                             let q716 := RankCircuits.Cash.Proof.leaf ⟨0, 81920, 0⟩ q709
                             let q717 := RankCircuits.Cash.Proof.leaf ⟨163840, 0, 0⟩ q706
                             have q718 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q714 q715 (@RankCircuits.Cash.Proof.aj ℝ q3 q716 q717)
                             let q720 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q528 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q275)) q118
                             have q721 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q527 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q722 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q275
                             have q723 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q721 (@RankCircuits.Cash.Proof.azl ℝ q3 q722)
                             have q724 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q723 q119 (@RankCircuits.Cash.Proof.azr ℝ q3 q722)
                             have q725 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q523 q116 q273 q175 (@RankCircuits.Cash.Proof.aj ℝ q3 q528 q118) q724
                             have q726 := @RankCircuits.Cash.L.weaken ℝ _ q174 1 3 rfl (RankCircuits.Cash.L.refute _ _ q194)
                             have q727 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q527 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q728 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q275 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q729 := @RankCircuits.Cash.Proof.both ℝ _ q528 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q275) (RankCircuits.Cash.Proof.leaf
                               ⟨0, 1, 0⟩ q527) q722 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q727 q728 q78
                             have q730 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q729 q486 q78
                             have q732 := fun (q719 : RankCircuits.Cash.L.D q720 3) => RankCircuits.Cash.L.orClash _ _ _ _ q725 q726 (RankCircuits.Cash.L.negD _ _ _ q730 q719)
                             have q733 := @RankCircuits.Cash.L.unpackD ℝ q3 q720 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q732)
                             have q734 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1310720, 0, 0⟩) (⟨1310720, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q108) rfl
                             have q735 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1310720, 0, 0⟩) (⟨1310720, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q527) rfl
                             have q736 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1310720, 0, 0⟩) (⟨0, 1310720, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q275) rfl
                             let q737 := RankCircuits.Cash.Proof.leaf ⟨1310720, 0, 0⟩ q527
                             let q738 := RankCircuits.Cash.Proof.leaf ⟨0, 1310720, 0⟩ q275
                             have q739 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q735 q736 (@RankCircuits.Cash.Proof.aj ℝ q3 q737 q738)
                             let q740 := RankCircuits.Cash.Proof.leaf ⟨1310720, 0, 0⟩ q108
                             have q741 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q737 q738) q740
                             have q742 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q739 q734 q741
                             let q744 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q341) 1 RankCircuits.Cash.Proof.eps
                             let q745 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q263 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q744)) q328
                             have q746 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q341
                             have q747 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q262 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q748 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q744
                             have q749 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q747 (@RankCircuits.Cash.Proof.azl ℝ q3 q748)
                             have q750 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q749 q329 (@RankCircuits.Cash.Proof.azr ℝ q3 q748)
                             have q751 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q260 q258 q746 q56 (@RankCircuits.Cash.Proof.aj ℝ q3 q263 q328) q750
                             have q752 := @RankCircuits.Cash.L.weaken ℝ _ q341 1 3 rfl (RankCircuits.Cash.L.refute _ _ q362)
                             have q753 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q255 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q754 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q262 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q755 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q744 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q756 := @RankCircuits.Cash.Proof.both ℝ _ q263 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q744) (RankCircuits.Cash.Proof.leaf
                               ⟨0, 1, 0⟩ q262) q748 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q754 q755 q78
                             have q757 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q756 q753 q78
                             have q759 := fun (q743 : RankCircuits.Cash.L.D q745 3) => RankCircuits.Cash.L.orClash _ _ _ _ q751 q752 (RankCircuits.Cash.L.negD _ _ _ q757 q743)
                             have q760 := @RankCircuits.Cash.L.unpackD ℝ q3 q745 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q759)
                             have q761 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q255) rfl
                             have q762 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q262) rfl
                             have q763 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q744) rfl
                             let q764 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q262
                             let q765 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q744
                             have q766 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q762 q763 (@RankCircuits.Cash.Proof.aj ℝ q3 q764 q765)
                             let q767 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q255
                             have q768 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q764 q765) q767
                             have q769 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q766 q761 q768
                             let q770 := RankCircuits.Cash.Proof.node q738 q765
                             have q771 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q738 q765) (@RankCircuits.Cash.Proof.aj ℝ q3 q737 q770)
                             let q772 := RankCircuits.Cash.Proof.node q737 q770
                             have q773 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q771 (@RankCircuits.Cash.Proof.aj ℝ q3 q764 q772)
                             let q774 := RankCircuits.Cash.Proof.node q740 q767
                             have q775 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q764 q772) q774
                             have q776 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q773 (@RankCircuits.Cash.Proof.aj ℝ q3 q740 q767) q775
                             have q777 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q733 q742) (RankCircuits.Cash.Proof.heqMul _ _ _ q760 q769) q776
                             have q778 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q674 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q779 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q674 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q780 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q509)
                             have q781 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q779 q780
                             have q782 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q672 q506 q578 q778 q781
                             have q783 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q509 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q784 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q674) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q509) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q674)
                               (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q509) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q779 q783 q78
                             have q785 := RankCircuits.Cash.L.negD _ _ 4 q784 (RankCircuits.Cash.L.packD _ _ q782)
                             have q786 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q674) rfl
                             have q787 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q509) rfl
                             let q788 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q509
                             have q789 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q786 q787 (@RankCircuits.Cash.Proof.aj ℝ q3 q675 q788)
                             have q790 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q606 q789 q785
                             have q791 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q675 q788) RankCircuits.Cash.Proof.Kind.eq q790
                             have q792 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80, 0, 0⟩) (⟨80, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q674) rfl
                             have q793 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨80, 0, 0⟩) (⟨0, 40, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q509) rfl
                             let q794 := RankCircuits.Cash.Proof.leaf ⟨80, 0, 0⟩ q674
                             let q795 := RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ q509
                             have q796 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q792 q793 (@RankCircuits.Cash.Proof.aj ℝ q3 q794 q795)
                             let q797 := RankCircuits.Cash.Proof.node q737 q794
                             let q798 := RankCircuits.Cash.Proof.node q770 q795
                             have q799 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q737 q794) (@RankCircuits.Cash.Proof.aj ℝ q3 q770 q795) (@RankCircuits.Cash.Proof.aj ℝ q3 q797 q798)
                             let q800 := RankCircuits.Cash.Proof.node q797 q798
                             have q801 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q799 (@RankCircuits.Cash.Proof.aj ℝ q3 q764 q800)
                             have q802 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q764 q800) q774
                             have q803 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q801 q802
                             have q804 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q777 (RankCircuits.Cash.Proof.heqMul _ _ _ q791 q796) q803
                             let q805 := RankCircuits.Cash.Proof.node q716 q798
                             have q806 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q716 q798) (@RankCircuits.Cash.Proof.aj ℝ q3 q797 q805)
                             let q807 := RankCircuits.Cash.Proof.node q797 q805
                             have q808 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q806 (@RankCircuits.Cash.Proof.aj ℝ q3 q764 q807)
                             let q809 := RankCircuits.Cash.Proof.node q717 q740
                             have q810 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q717 q740) (@RankCircuits.Cash.Proof.aj ℝ q3 q809 q767)
                             have q811 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q764 q807) (RankCircuits.Cash.Proof.node q809 q767)
                             have q812 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q808 q810 q811
                             have q813 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q713 q718) q804 q812
                             have q814 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q512 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q815 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q512 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q816 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q512) q591 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q512) RankCircuits.Cash.Proof.z q591 q815
                               (@RankCircuits.Cash.Proof.azl ℝ q3 q591)
                             have q817 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q508 q552 q582 q814 q816
                             have q818 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q551 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q819 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q815 q818 q78
                             have q820 := RankCircuits.Cash.L.negD _ _ 4 q819 (RankCircuits.Cash.L.packD _ _ q817)
                             have q821 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q512) rfl
                             have q822 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q551) rfl
                             let q823 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q551
                             have q824 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q821 q822 (@RankCircuits.Cash.Proof.aj ℝ q3 q513 q823)
                             have q825 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q606 q824 q820
                             have q826 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q513 q823) RankCircuits.Cash.Proof.Kind.eq q825
                             have q827 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q512) rfl
                             have q828 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨20, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q551) rfl
                             let q829 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q512
                             let q830 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q551
                             have q831 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q827 q828 (@RankCircuits.Cash.Proof.aj ℝ q3 q829 q830)
                             have q832 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q337
                             let q833 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q337) 1 RankCircuits.Cash.Proof.eps
                             have q834 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q833 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q835 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q833 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q836 := @RankCircuits.Cash.Proof.left1 ℝ _ q327 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q833) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q833) RankCircuits.Cash.Proof.z q327 q835
                               (@RankCircuits.Cash.Proof.azr ℝ q3 q327)
                             have q837 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q832 q326 q62 q834 q836
                             have q838 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q837)
                             have q839 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q324) rfl
                             have q840 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q833) (@Eq.refl Bool true)
                             let q841 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q324
                             let q842 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q833
                             have q843 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q839 q840 (@RankCircuits.Cash.Proof.aj ℝ q3 q841 q842)
                             have q844 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q826 q831) (RankCircuits.Cash.Proof.heqMul _ _ _ q838 q843) (@RankCircuits.Cash.Proof.right0 ℝ _ q841 q842 _ _ _
                               (@RankCircuits.Cash.Proof.left1 ℝ _ q829 q830 q841 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q830 q841) (@RankCircuits.Cash.Proof.aj ℝ _ q829 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q842))
                             have q845 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q22
                             let q846 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q22) 1 RankCircuits.Cash.Proof.eps
                             have q847 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q846 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q848 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q846 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q849 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                             have q850 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q848 (@RankCircuits.Cash.Proof.azr ℝ q3 q849)
                             have q851 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q845 q17 q20 q847 q850
                             have q852 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q851)
                             have q853 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q844 q852 (@RankCircuits.Cash.Proof.both ℝ _ _ q842 q849 _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q829 _ q849 _ _
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ q849) (@RankCircuits.Cash.Proof.aj ℝ _ q829 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q842 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q854 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q28
                             have q855 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q25
                             let q856 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q28) 1 RankCircuits.Cash.Proof.eps
                             have q857 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q856 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q858 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q856 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q859 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q25) 1 RankCircuits.Cash.Proof.eps
                             let q860 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q859
                             have q861 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q858 (@RankCircuits.Cash.Proof.azr ℝ q3 q860)
                             have q862 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q854 q855 q26 q857 q861
                             have q863 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q862)
                             have q864 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q859) (@Eq.refl Bool true)
                             have q865 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q856) (@Eq.refl Bool true)
                             let q866 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q859
                             let q867 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q856
                             have q868 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q864 q865 (@RankCircuits.Cash.Proof.aj ℝ q3 q866 q867)
                             have q869 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q853 (RankCircuits.Cash.Proof.heqMul _ _ _ q863 q868) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q866 q867 _ _ _
                               (@RankCircuits.Cash.Proof.left1 ℝ _ q829 _ q866 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q866) (@RankCircuits.Cash.Proof.aj ℝ _ q829 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q867)
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             let q870 := RankCircuits.Cash.Proof.node q829 q737
                             have q871 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q737 q829) (@RankCircuits.Cash.Proof.aj ℝ q3 q870 q794)
                             let q872 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q830 q841) q849) q866
                             let q873 := RankCircuits.Cash.Proof.node q870 q794
                             let q874 := RankCircuits.Cash.Proof.node q805 q872
                             have q875 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q871 (@RankCircuits.Cash.Proof.aj ℝ q3 q805 q872) (@RankCircuits.Cash.Proof.aj ℝ q3 q873 q874)
                             let q876 := RankCircuits.Cash.Proof.node q873 q874
                             have q877 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q875 (@RankCircuits.Cash.Proof.aj ℝ q3 q764 q876)
                             let q878 := RankCircuits.Cash.Proof.node q867 q717
                             have q879 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q717 q867) (@RankCircuits.Cash.Proof.aj ℝ q3 q878 q740)
                             let q880 := RankCircuits.Cash.Proof.node q842 q767
                             let q881 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q846
                             have q882 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q767 q842) (@RankCircuits.Cash.Proof.aj ℝ q3 q880 q881)
                             let q883 := RankCircuits.Cash.Proof.node q878 q740
                             let q884 := RankCircuits.Cash.Proof.node q880 q881
                             have q885 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q879 q882 (@RankCircuits.Cash.Proof.aj ℝ q3 q883 q884)
                             have q886 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q764 q876) (RankCircuits.Cash.Proof.node q883 q884)
                             have q887 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q877 q885 q886
                             have q888 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q813 q869 q887
                             have q889 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q512 (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) rfl
                             have q890 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q527 (⟨0, 1310720, 0⟩) (⟨1310720, 0, 0⟩) rfl
                             have q891 := @RankCircuits.Cash.Proof.both ℝ _ q519 q534 q829 q737 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q889 q890 q78
                             have q892 := @RankCircuits.Cash.Proof.left1 ℝ _ q498 q538 q870 RankCircuits.Cash.Proof.z q498 q891 (@RankCircuits.Cash.Proof.azr ℝ q3 q498)
                             let q893 := RankCircuits.Cash.Proof.node q498 q647
                             have q894 := @RankCircuits.Cash.Proof.left0 ℝ _ q539 q647 q870 q498 q893 q892 (@RankCircuits.Cash.Proof.aj ℝ q3 q498 q647)
                             have q895 := @RankCircuits.Cash.Proof.left1 ℝ _ q658 q649 q870 q893 (RankCircuits.Cash.Proof.node q658 q893) q894 (@RankCircuits.Cash.Proof.aj ℝ q3 q658 q893)
                             have q896 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q674 (⟨0, 80, 0⟩) (⟨80, 0, 0⟩) rfl
                             have q897 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q895 q896 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                             have q898 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q551 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                             have q899 := @RankCircuits.Cash.Proof.right0 ℝ _ q830 q841 q648 RankCircuits.Cash.Proof.z q841 q898 (@RankCircuits.Cash.Proof.azl ℝ q3 q841)
                             let q900 := RankCircuits.Cash.Proof.node q841 q849
                             have q901 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q830 q841) q849 q648 q841 q900 q899 (@RankCircuits.Cash.Proof.aj ℝ q3 q841 q849)
                             have q902 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q901 (@RankCircuits.Cash.Proof.aj ℝ q3 q900 q866)
                             have q903 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q509 (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
                             have q904 := @RankCircuits.Cash.Proof.right1 ℝ _ q770 q795 q520 RankCircuits.Cash.Proof.z q770 q903 (@RankCircuits.Cash.Proof.azr ℝ q3 q770)
                             let q905 := RankCircuits.Cash.Proof.node q716 q770
                             have q906 := @RankCircuits.Cash.Proof.right1 ℝ _ q716 q798 q520 q770 q905 q904 (@RankCircuits.Cash.Proof.aj ℝ q3 q716 q770)
                             let q907 := RankCircuits.Cash.Proof.node q900 q866
                             have q908 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q906 q902 (@RankCircuits.Cash.Proof.aj ℝ q3 q905 q907)
                             have q909 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q897 q908 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             let q910 := RankCircuits.Cash.Proof.node q764 q497
                             have q911 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q497 q764) (@RankCircuits.Cash.Proof.aj ℝ q3 q910 q694)
                             have q912 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q910 q694) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q658 q893) (RankCircuits.Cash.Proof.node q905 q907))
                             have q913 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q911 q909 q912
                             have q914 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q108 (⟨655360, 0, 0⟩) (⟨1310720, 0, 0⟩) (⟨1966080, 0, 0⟩) rfl
                             let q915 := RankCircuits.Cash.Proof.leaf ⟨1966080, 0, 0⟩ q108
                             have q916 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q914 (@RankCircuits.Cash.Proof.aj ℝ q3 q535 q915)
                             let q917 := RankCircuits.Cash.Proof.node q535 q915
                             have q918 := @RankCircuits.Cash.Proof.aj ℝ q3 q917 (RankCircuits.Cash.Proof.leaf ⟨0, 2487735122400, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q919 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q916 q918
                             let q920 := RankCircuits.Cash.Proof.node q917 (RankCircuits.Cash.Proof.leaf ⟨0, 2487735122400, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q921 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q919 (@RankCircuits.Cash.Proof.aj ℝ q3 q878 q920)
                             let q922 := RankCircuits.Cash.Proof.node q448 q881
                             have q923 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q448 q881) (@RankCircuits.Cash.Proof.aj ℝ q3 q880 q922)
                             have q924 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q878 q920) (RankCircuits.Cash.Proof.node q880 q922)
                             have q925 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q921 q923 q924
                             have q926 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q913 q925 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q927 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q703 q888 q926
                             have q928 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q262 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                             have q929 := @RankCircuits.Cash.Proof.left1 ℝ _ q251 q269 q764 RankCircuits.Cash.Proof.z q251 q928 (@RankCircuits.Cash.Proof.azr ℝ q3 q251)
                             have q930 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q278 (⟨0, 655360, 0⟩) (⟨655360, 0, 0⟩) rfl
                             have q931 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q251 q269) q285 q764 q497 q251 RankCircuits.Cash.Proof.z q251 q929 q930 (@RankCircuits.Cash.Proof.azr ℝ q3 q251)
                             have q932 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q294 (⟨0, 1280, 0⟩) (⟨1280, 0, 0⟩) rfl
                             have q933 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q397 (⟨0, 160, 0⟩) (⟨160, 0, 0⟩) rfl
                             have q934 := @RankCircuits.Cash.Proof.both ℝ _ q318 q404 q609 q689 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q608 q933 q78
                             have q935 := @RankCircuits.Cash.Proof.both ℝ _ q301 (RankCircuits.Cash.Proof.node q318 q404) q641 q692 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q932 q934 q78
                             have q936 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q931 q935 (@RankCircuits.Cash.Proof.azr ℝ q3 q251)
                             have q937 := @RankCircuits.Cash.Proof.left1 ℝ _ q423 q411 (RankCircuits.Cash.Proof.node q910 q694) q251 (RankCircuits.Cash.Proof.node q423 q251) q936 (@RankCircuits.Cash.Proof.aj ℝ q3 q423 q251)
                             have q938 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q107 (⟨640, 0, 0⟩) (⟨0, 640, 0⟩) rfl
                             have q939 := @RankCircuits.Cash.Proof.right1 ℝ _ q646 q642 q233 RankCircuits.Cash.Proof.z q646 q938 (@RankCircuits.Cash.Proof.azr ℝ q3 q646)
                             have q940 := @RankCircuits.Cash.Proof.right1 ℝ _ q498 q647 q233 q646 (RankCircuits.Cash.Proof.node q498 q646) q939 (@RankCircuits.Cash.Proof.aj ℝ q3 q498 q646)
                             have q941 := @RankCircuits.Cash.Proof.aj ℝ q3 q658 (RankCircuits.Cash.Proof.node q498 q646)
                             have q942 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q940 q941
                             have q943 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q275 (⟨1310720, 0, 0⟩) (⟨0, 1310720, 0⟩) rfl
                             have q944 := @RankCircuits.Cash.Proof.right0 ℝ _ q738 q765 q286 RankCircuits.Cash.Proof.z q765 q943 (@RankCircuits.Cash.Proof.azl ℝ q3 q765)
                             have q945 := @RankCircuits.Cash.Proof.right1 ℝ _ q716 q770 q286 q765 (RankCircuits.Cash.Proof.node q716 q765) q944 (@RankCircuits.Cash.Proof.aj ℝ q3 q716 q765)
                             have q946 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q324 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                             have q947 := @RankCircuits.Cash.Proof.right0 ℝ _ q841 q849 q379 RankCircuits.Cash.Proof.z q849 q946 (@RankCircuits.Cash.Proof.azl ℝ q3 q849)
                             have q948 := @RankCircuits.Cash.Proof.right0 ℝ _ q900 q866 q379 q849 (RankCircuits.Cash.Proof.node q849 q866) q947 (@RankCircuits.Cash.Proof.aj ℝ q3 q849 q866)
                             have q949 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q716 q765) (RankCircuits.Cash.Proof.node q849 q866)
                             have q950 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q945 q948 q949
                             have q951 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q942 q950 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q952 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q937 q951 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q953 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q108 (⟨640, 0, 0⟩) (⟨1966080, 0, 0⟩) (⟨1966720, 0, 0⟩) rfl
                             let q954 := RankCircuits.Cash.Proof.leaf ⟨1966720, 0, 0⟩ q108
                             have q955 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q953 (@RankCircuits.Cash.Proof.aj ℝ q3 q535 q954)
                             have q956 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 246701090975659887600, 17856⟩) (⟨0, 2487735122400, 17856⟩) (⟨0, 246701093463395010000, 17856⟩) rfl
                             have q957 := @RankCircuits.Cash.Proof.aj ℝ q3 q252 (RankCircuits.Cash.Proof.leaf ⟨0, 246701093463395010000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q958 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q956 q957
                             let q959 := RankCircuits.Cash.Proof.node q535 q954
                             let q960 := RankCircuits.Cash.Proof.node q252 (RankCircuits.Cash.Proof.leaf ⟨0, 246701093463395010000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q961 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q955 q958 (@RankCircuits.Cash.Proof.aj ℝ q3 q959 q960)
                             let q962 := RankCircuits.Cash.Proof.node q959 q960
                             have q963 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q961 (@RankCircuits.Cash.Proof.aj ℝ q3 q878 q962)
                             have q964 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q255 (⟨68, 0, 0⟩) (⟨32, 0, 0⟩) (⟨100, 0, 0⟩) rfl
                             let q965 := RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ q255
                             have q966 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q964 (@RankCircuits.Cash.Proof.aj ℝ q3 q842 q965)
                             let q967 := RankCircuits.Cash.Proof.node q842 q965
                             let q968 := RankCircuits.Cash.Proof.node q922 q416
                             have q969 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q966 (@RankCircuits.Cash.Proof.ajs ℝ q3 q416 q922) (@RankCircuits.Cash.Proof.aj ℝ q3 q967 q968)
                             have q970 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q878 q962) (RankCircuits.Cash.Proof.node q967 q968)
                             have q971 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q963 q969 q970
                             have q972 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q952 q971 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q973 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q434 q927 q972
                             have q974 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Real.log q11)
                             have q975 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q11) q974
                             let q976 := RankCircuits.Cash.Proof.pre (Real.log q11) 1 RankCircuits.Cash.Proof.eps
                             have q977 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q976 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q978 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q976 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q979 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q856)
                             have q980 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q978 q979
                             have q981 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q975 q854 q29 q977 q980
                             have q982 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q981)
                             have q983 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q856) rfl
                             have q984 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q976) (@Eq.refl Bool true)
                             let q985 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q856
                             let q986 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q976
                             have q987 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q983 q984 (@RankCircuits.Cash.Proof.aj ℝ q3 q985 q986)
                             have q988 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q183
                             have q989 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q108 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q990 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q108 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q991 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q183) 1 RankCircuits.Cash.Proof.eps
                             let q992 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q991
                             have q993 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q990 (@RankCircuits.Cash.Proof.azr ℝ q3 q992)
                             have q994 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q116 q988 q184 q989 q993
                             have q995 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q994)
                             have q996 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2621440, 0⟩) (⟨0, 2621440, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q991) (@Eq.refl Bool true)
                             have q997 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2621440, 0⟩) (⟨5242880, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q108) rfl
                             let q998 := RankCircuits.Cash.Proof.leaf ⟨0, 2621440, 0⟩ q991
                             have q999 := @RankCircuits.Cash.Proof.aj ℝ q3 q998 (RankCircuits.Cash.Proof.leaf ⟨5242880, 0, 0⟩ q108)
                             have q1000 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q996 q997 q999
                             have q1001 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q982 q987) (RankCircuits.Cash.Proof.heqMul _ _ _ q995 q1000) (@RankCircuits.Cash.Proof.left0 ℝ _ q985 q986 _ _ _
                               (@RankCircuits.Cash.Proof.right0 ℝ _ q998 _ q985 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q985 q998) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q986))
                             let q1003 := RankCircuits.Cash.Proof.node q441 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q706) q118)
                             have q1004 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q440 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q1005 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q706
                             have q1006 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q119 (@RankCircuits.Cash.Proof.azr ℝ q3 q1005)
                             have q1007 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1004 q1006 (@RankCircuits.Cash.Proof.azl ℝ q3 q1005)
                             have q1008 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q436 q116 q704 q160 (@RankCircuits.Cash.Proof.aj ℝ q3 q441 q118) q1007
                             have q1009 := @RankCircuits.Cash.L.weaken ℝ _ q159 1 3 rfl (RankCircuits.Cash.L.refute _ _ q204)
                             have q1010 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q440 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1011 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q706 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q1012 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q706) q118 q1005 q109 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1011 q486 q78
                             have q1013 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1010 q1012 q78
                             have q1015 := fun (q1002 : RankCircuits.Cash.L.D q1003 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1008 q1009 (RankCircuits.Cash.L.negD _ _ _ q1013 q1002)
                             have q1016 := @RankCircuits.Cash.L.unpackD ℝ q3 q1003 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1015)
                             have q1017 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨163840, 0, 0⟩) (⟨163840, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q440) rfl
                             have q1018 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨163840, 0, 0⟩) (⟨0, 163840, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q706) rfl
                             have q1019 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨163840, 0, 0⟩) (⟨163840, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q108) rfl
                             let q1020 := RankCircuits.Cash.Proof.leaf ⟨0, 163840, 0⟩ q706
                             let q1021 := RankCircuits.Cash.Proof.leaf ⟨163840, 0, 0⟩ q108
                             have q1022 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1018 q1019 (@RankCircuits.Cash.Proof.aj ℝ q3 q1020 q1021)
                             let q1023 := RankCircuits.Cash.Proof.leaf ⟨163840, 0, 0⟩ q440
                             have q1024 := @RankCircuits.Cash.Proof.aj ℝ q3 q1023 (RankCircuits.Cash.Proof.node q1020 q1021)
                             have q1025 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1017 q1022 q1024
                             have q1026 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q108 (⟨5242880, 0, 0⟩) (⟨163840, 0, 0⟩) (⟨5406720, 0, 0⟩) rfl
                             let q1027 := RankCircuits.Cash.Proof.node q985 q998
                             let q1028 := RankCircuits.Cash.Proof.node q1027 q1020
                             let q1029 := RankCircuits.Cash.Proof.leaf ⟨5406720, 0, 0⟩ q108
                             have q1030 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q1027 q1020) q1026 (@RankCircuits.Cash.Proof.aj ℝ q3 q1028 q1029)
                             let q1031 := RankCircuits.Cash.Proof.node q1028 q1029
                             have q1032 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1030 (@RankCircuits.Cash.Proof.aj ℝ q3 q1031 q986)
                             have q1033 := @RankCircuits.Cash.Proof.aj ℝ q3 q1023 (RankCircuits.Cash.Proof.node q1031 q986)
                             have q1034 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1032 q1033
                             have q1035 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1001 (RankCircuits.Cash.Proof.heqMul _ _ _ q1016 q1025) q1034
                             let q1037 := RankCircuits.Cash.Proof.node q992 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q524) q118)
                             have q1038 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q991 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q1039 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q524
                             have q1040 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q119 (@RankCircuits.Cash.Proof.azr ℝ q3 q1039)
                             have q1041 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1038 q1040 (@RankCircuits.Cash.Proof.azl ℝ q3 q1039)
                             have q1042 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q988 q116 q522 q181 (@RankCircuits.Cash.Proof.aj ℝ q3 q992 q118) q1041
                             have q1043 := @RankCircuits.Cash.L.weaken ℝ _ q180 1 3 rfl (RankCircuits.Cash.L.refute _ _ q190)
                             have q1044 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q991 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1045 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q524 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q1046 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q524) q118 q1039 q109 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1045 q486 q78
                             have q1047 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1044 q1046 q78
                             have q1049 := fun (q1036 : RankCircuits.Cash.L.D q1037 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1042 q1043 (RankCircuits.Cash.L.negD _ _ _ q1047 q1036)
                             have q1050 := @RankCircuits.Cash.L.unpackD ℝ q3 q1037 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1049)
                             have q1051 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2621440, 0, 0⟩) (⟨2621440, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q991) rfl
                             have q1052 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2621440, 0, 0⟩) (⟨0, 2621440, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q524) rfl
                             have q1053 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2621440, 0, 0⟩) (⟨2621440, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q108) rfl
                             let q1054 := RankCircuits.Cash.Proof.leaf ⟨0, 2621440, 0⟩ q524
                             let q1055 := RankCircuits.Cash.Proof.leaf ⟨2621440, 0, 0⟩ q108
                             have q1056 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1052 q1053 (@RankCircuits.Cash.Proof.aj ℝ q3 q1054 q1055)
                             let q1057 := RankCircuits.Cash.Proof.leaf ⟨2621440, 0, 0⟩ q991
                             have q1058 := @RankCircuits.Cash.Proof.aj ℝ q3 q1057 (RankCircuits.Cash.Proof.node q1054 q1055)
                             have q1059 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1051 q1056 q1058
                             have q1061 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                             have q1062 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl
                             have q1063 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q19 rfl
                             have q1064 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                             have q1065 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
                             have q1066 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q19 rfl
                             have q1067 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                             have q1068 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q19 rfl
                             have q1069 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1070 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q87 q87 q452 q452 q1068 q1069
                             have q1071 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q1070 q87 q1065 q452 q1066 q1067
                             have q1072 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q1071 q1071 q1062 q1062 q1063 q1064
                             have q1073 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨64, 0, 0⟩) rfl
                             have q1074 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q19 rfl
                             have q1075 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q1072 q451 q1073 q453 q1074 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                             have q1076 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999⟩) rfl
                             have q1077 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1000000, 0, 0⟩) rfl
                             have q1078 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                             have q1079 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                             have q1080 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q1081 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1080 q1079 q78
                             have q1082 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q1061 q1075 q1076 q1077 q1078 q1081
                             have q1083 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q19 rfl
                             have q1084 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                             have q1085 := RankCircuits.Cash.L.posScaleD _ _ _ _ q1076 q1083 q1084
                             have q1086 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                             have q1087 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q19 rfl
                             have q1088 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 1000000) q1087
                             have q1089 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q1088 q1083
                             have q1090 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 1 1000000) q1089
                             have q1091 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1090 q352 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q1092 := And.left (And.right (And.right (And.right (eps_small e))))
                             have q1093 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1091 q1092
                             have q1094 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q350) rfl
                             have q1095 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1078 q1094 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q1096 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q1077 q1095 (RankCircuits.Cash.L.packD _ _ q1093)
                             have q1097 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1098 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q350 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                             have q1099 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1097 q1098 q78
                             have q1100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q19 rfl
                             have q1101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q350) rfl
                             have q1102 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1100 q1101 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q1103 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q1076 q1102 (RankCircuits.Cash.L.negD _ _ _ q1099 q1096)
                             have q1104 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                             have q1105 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q350)
                             have q1106 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1104 q1105
                             have q1107 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1108 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                             have q1109 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1108 (@RankCircuits.Cash.Proof.azr ℝ q3 q118)
                             have q1110 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1107 q1109 (@RankCircuits.Cash.Proof.azl ℝ q3 q118)
                             have q1112 := fun (q1060 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q118 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                               (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q116 q1082 q1106 q1110 1 _ _ _
                               (RankCircuits.Cash.L.packD _ _ q186) q1085 q1103 q1060 (@Eq.refl Bool true)
                             have q1113 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1107 (@RankCircuits.Cash.Proof.both ℝ _ q118 _ q109 _ _ _ _ q486 q1108 q78) q78
                             have q1114 := RankCircuits.Cash.L.negD _ _ _ q1113 (RankCircuits.Cash.L.refute _ _ q1112)
                             have q1115 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                               (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) RankCircuits.Cash.Proof.Kind.ge q1114
                             have q1116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9999900, 0, 0⟩) (⟨0, 9999900, 0⟩) q463 rfl
                             have q1117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9999900, 0, 0⟩) (⟨0, 9999900, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q108) rfl
                             have q1118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨9999900, 0, 0⟩) (⟨0, 59999400, 0⟩) q92 rfl
                             have q1119 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1117 q1118 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q1120 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 9999900, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 9999900, 0⟩ q108) (RankCircuits.Cash.Proof.leaf ⟨0, 59999400, 0⟩
                               (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                             have q1121 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1116 q1119 q1120
                             have q1122 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1115 q469 q1121
                             let q1124 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q137) 1 RankCircuits.Cash.Proof.eps
                             let q1125 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q140) 1 RankCircuits.Cash.Proof.eps
                             let q1126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1125
                             let q1127 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q118 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1124)) q1126
                             have q1128 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q140
                             have q1129 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q137
                             have q1130 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q1125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             let q1131 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1124
                             have q1132 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q119 (@RankCircuits.Cash.Proof.azl ℝ q3 q1131)
                             have q1133 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1132 q1130 (@RankCircuits.Cash.Proof.azr ℝ q3 q1131)
                             have q1134 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1128 q116 q1129 q138 (@RankCircuits.Cash.Proof.ajs ℝ q3 q1126 q118) q1133
                             have q1135 := @RankCircuits.Cash.L.weaken ℝ _ q137 1 3 rfl (RankCircuits.Cash.L.refute _ _ q216)
                             have q1136 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q1125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1137 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q1124 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q1138 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q486 q1137 q78
                             have q1139 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1138 q1136 q78
                             have q1141 := fun (q1123 : RankCircuits.Cash.L.D q1127 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1134 q1135 (RankCircuits.Cash.L.negD _ _ _ q1139 q1123)
                             have q1142 := @RankCircuits.Cash.L.unpackD ℝ q3 q1127 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1141)
                             have q1143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5120, 0, 0⟩) (⟨5120, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q1125) rfl
                             have q1144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5120, 0, 0⟩) (⟨5120, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q108) rfl
                             have q1145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5120, 0, 0⟩) (⟨0, 5120, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q1124) rfl
                             have q1146 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1144 q1145 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             let q1147 := RankCircuits.Cash.Proof.leaf ⟨0, 5120, 0⟩ q1124
                             let q1148 := RankCircuits.Cash.Proof.leaf ⟨5120, 0, 0⟩ q1125
                             have q1149 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨5120, 0, 0⟩ q108) q1147) q1148
                             have q1150 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1146 q1143 q1149
                             have q1151 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q108 (⟨0, 9999900, 0⟩) (⟨5120, 0, 0⟩) (⟨0, 9994780, 0⟩) rfl
                             let q1152 := RankCircuits.Cash.Proof.leaf ⟨0, 9994780, 0⟩ q108
                             have q1153 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1151 (@RankCircuits.Cash.Proof.aj ℝ q3 q1152 q1147)
                             let q1154 := RankCircuits.Cash.Proof.node q1152 q1147
                             have q1155 := @RankCircuits.Cash.Proof.aj ℝ q3 q1154 (RankCircuits.Cash.Proof.leaf ⟨0, 59999400, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q1156 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1153 q1155
                             let q1157 := RankCircuits.Cash.Proof.node q1154 (RankCircuits.Cash.Proof.leaf ⟨0, 59999400, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q1158 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1156 (@RankCircuits.Cash.Proof.aj ℝ q3 q1157 q1148)
                             have q1159 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 9999900, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q1157 q1148)
                             have q1160 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1158 q1159
                             have q1161 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1122 (RankCircuits.Cash.Proof.heqMul _ _ _ q1142 q1150) q1160
                             have q1162 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q108 (⟨2621440, 0, 0⟩) (⟨0, 9994780, 0⟩) (⟨0, 7373340, 0⟩) rfl
                             let q1163 := RankCircuits.Cash.Proof.leaf ⟨0, 7373340, 0⟩ q108
                             have q1164 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1162 (@RankCircuits.Cash.Proof.aj ℝ q3 q1163 q1147)
                             let q1165 := RankCircuits.Cash.Proof.node q1163 q1147
                             have q1166 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1164 (@RankCircuits.Cash.Proof.aj ℝ q3 q1054 q1165)
                             let q1167 := RankCircuits.Cash.Proof.node q1054 q1165
                             have q1168 := @RankCircuits.Cash.Proof.aj ℝ q3 q1167 (RankCircuits.Cash.Proof.leaf ⟨0, 59999400, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q1169 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1166 q1168
                             let q1170 := RankCircuits.Cash.Proof.node q1167 (RankCircuits.Cash.Proof.leaf ⟨0, 59999400, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q1171 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1169 (@RankCircuits.Cash.Proof.aj ℝ q3 q1057 q1170)
                             let q1172 := RankCircuits.Cash.Proof.node q1057 q1170
                             have q1173 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1171 (@RankCircuits.Cash.Proof.aj ℝ q3 q1172 q1148)
                             have q1174 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 9999900, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q1172 q1148)
                             have q1175 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1173 q1174
                             have q1176 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1050 q1059) q1161 q1175
                             have q1177 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q152
                             let q1178 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q152) 1 RankCircuits.Cash.Proof.eps
                             have q1179 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q1178 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1180 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q1178 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1181 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q241)
                             have q1182 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1180 q1181
                             have q1183 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1177 q239 q150 q1179 q1182
                             have q1184 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1183)
                             have q1185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20480, 0⟩) (⟨0, 20480, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q241) rfl
                             have q1186 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 20480, 0⟩) (⟨40960, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q1178) (@Eq.refl Bool true)
                             let q1187 := RankCircuits.Cash.Proof.leaf ⟨0, 20480, 0⟩ q241
                             let q1188 := RankCircuits.Cash.Proof.leaf ⟨40960, 0, 0⟩ q1178
                             have q1189 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1185 q1186 (@RankCircuits.Cash.Proof.aj ℝ q3 q1187 q1188)
                             have q1190 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                             have q1191 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                             have q1192 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q1193 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1191 q1192
                             have q1194 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q87 q1193)
                             have q1195 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1196 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1191 q1195 q78
                             have q1197 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q19 rfl
                             have q1198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q92 rfl
                             have q1199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1197 q1198 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q1200 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q1190 q1199 (RankCircuits.Cash.L.negD _ _ 1 q1196 q1194)
                             have q1201 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                             have q1202 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1097 q1201 q78
                             have q1203 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                               (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                               (RankCircuits.Cash.L.negD _ _ _ q1202 q1200)
                             have q1204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨42750041994928252371413961, 0, 4464249999⟩) (⟨0, 42750041994928252371413961, 4464249999⟩) q19 rfl
                             have q1205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨42750041994928252371413961, 0, 4464249999⟩) (⟨246701094534804295800, 0, 17856⟩) q92 rfl
                             have q1206 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1204 q1205 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q1207 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1203 q97 q1206
                             have q1208 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1184 q1189) q1207 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
                               (@RankCircuits.Cash.Proof.left0 ℝ _ q1187 q1188 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1187 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1188)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q1209 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 59999400, 0⟩) (⟨246701094534804295800, 0, 17856⟩) (⟨246701093463395010000, 0, 17856⟩) rfl
                             have q1210 := @RankCircuits.Cash.Proof.aj ℝ q3 q1187 (RankCircuits.Cash.Proof.leaf ⟨246701093463395010000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q1211 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1209 q1210
                             let q1212 := RankCircuits.Cash.Proof.node q1187 (RankCircuits.Cash.Proof.leaf ⟨246701093463395010000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q1213 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1211 (@RankCircuits.Cash.Proof.aj ℝ q3 q1167 q1212)
                             let q1214 := RankCircuits.Cash.Proof.node q1167 q1212
                             have q1215 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1213 (@RankCircuits.Cash.Proof.aj ℝ q3 q1057 q1214)
                             let q1216 := RankCircuits.Cash.Proof.node q1057 q1214
                             let q1217 := RankCircuits.Cash.Proof.node q1148 q1188
                             have q1218 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1215 (@RankCircuits.Cash.Proof.aj ℝ q3 q1148 q1188) (@RankCircuits.Cash.Proof.aj ℝ q3 q1216 q1217)
                             have q1219 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 9999900, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 42750041994928252371413961, 4464249999⟩ RankCircuits.Cash.Proof.eps)
                             have q1220 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 42750041994928252371413961, 4464249999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                               ⟨0, 9999900, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                               (RankCircuits.Cash.Proof.node q1216 q1217)
                             have q1221 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1219 q1218 q1220
                             have q1222 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q1176 q1208 q1221
                             have q1223 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q108 (⟨5406720, 0, 0⟩) (⟨0, 7373340, 0⟩) (⟨0, 1966620, 0⟩) rfl
                             let q1224 := RankCircuits.Cash.Proof.leaf ⟨0, 1966620, 0⟩ q108
                             have q1225 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1223 (@RankCircuits.Cash.Proof.aj ℝ q3 q1224 q1147)
                             let q1226 := RankCircuits.Cash.Proof.node q1224 q1147
                             have q1227 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1225 (@RankCircuits.Cash.Proof.aj ℝ q3 q1054 q1226)
                             let q1228 := RankCircuits.Cash.Proof.node q1054 q1226
                             have q1229 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1227 (@RankCircuits.Cash.Proof.aj ℝ q3 q1228 q1212)
                             have q1230 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q991 (⟨0, 2621440, 0⟩) (⟨2621440, 0, 0⟩) rfl
                             have q1231 := @RankCircuits.Cash.Proof.left1 ℝ _ q985 q998 q1057 RankCircuits.Cash.Proof.z q985 q1230 (@RankCircuits.Cash.Proof.azr ℝ q3 q985)
                             let q1232 := RankCircuits.Cash.Proof.node q985 q1020
                             have q1233 := @RankCircuits.Cash.Proof.left0 ℝ _ q1027 q1020 q1057 q985 q1232 q1231 (@RankCircuits.Cash.Proof.aj ℝ q3 q985 q1020)
                             let q1234 := RankCircuits.Cash.Proof.node q1228 q1212
                             have q1235 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1233 q1229 (@RankCircuits.Cash.Proof.aj ℝ q3 q1232 q1234)
                             let q1236 := RankCircuits.Cash.Proof.node q1232 q1234
                             let q1237 := RankCircuits.Cash.Proof.node q1217 q986
                             have q1238 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1235 (@RankCircuits.Cash.Proof.ajs ℝ q3 q986 q1217) (@RankCircuits.Cash.Proof.aj ℝ q3 q1236 q1237)
                             have q1239 := @RankCircuits.Cash.Proof.aj ℝ q3 q1023 (RankCircuits.Cash.Proof.leaf ⟨0, 9999900, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             let q1240 := RankCircuits.Cash.Proof.node q1023 (RankCircuits.Cash.Proof.leaf ⟨0, 9999900, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q1241 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 42750041994928252371413961, 4464249999⟩ RankCircuits.Cash.Proof.eps) q1240
                             have q1242 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1239 q1241
                             have q1243 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 42750041994928252371413961, 4464249999⟩ RankCircuits.Cash.Proof.eps) q1240)
                               (RankCircuits.Cash.Proof.node q1236 q1237)
                             have q1244 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1242 q1238 q1243
                             have q1245 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q1035 q1222 q1244
                             have q1246 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q244 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1247 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q244 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1248 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q244) q1126 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q244) RankCircuits.Cash.Proof.z q1126 q1247
                               (@RankCircuits.Cash.Proof.azl ℝ q3 q1126)
                             have q1249 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q240 q1128 q142 q1246 q1248
                             have q1250 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1247 q1136 q78
                             have q1251 := RankCircuits.Cash.L.negD _ _ 4 q1250 (RankCircuits.Cash.L.packD _ _ q1249)
                             have q1252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q244) rfl
                             have q1253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q1125) rfl
                             let q1254 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1125
                             have q1255 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1252 q1253 (@RankCircuits.Cash.Proof.aj ℝ q3 q245 q1254)
                             have q1256 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q606 q1255 q1251
                             have q1257 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q245 q1254) RankCircuits.Cash.Proof.Kind.eq q1256
                             have q1258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10240, 0, 0⟩) (⟨10240, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q244) rfl
                             have q1259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨10240, 0, 0⟩) (⟨0, 5120, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q1125) rfl
                             let q1260 := RankCircuits.Cash.Proof.leaf ⟨10240, 0, 0⟩ q244
                             let q1261 := RankCircuits.Cash.Proof.leaf ⟨0, 5120, 0⟩ q1125
                             have q1262 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1258 q1259 (@RankCircuits.Cash.Proof.aj ℝ q3 q1260 q1261)
                             have q1263 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q339
                             have q1264 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q744 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1265 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q744 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q1266 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q339) 1 RankCircuits.Cash.Proof.eps
                             let q1267 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1266
                             have q1268 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1265 (@RankCircuits.Cash.Proof.azl ℝ q3 q1267)
                             have q1269 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q746 q1263 q58 q1264 q1268
                             have q1270 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q1266 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1271 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1265 q1270 q78
                             have q1272 := RankCircuits.Cash.L.negD _ _ 4 q1271 (RankCircuits.Cash.L.packD _ _ q1269)
                             have q1273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q744) rfl
                             have q1274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q1266) rfl
                             have q1275 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1273 q1274 (@RankCircuits.Cash.Proof.aj ℝ _ q748 _)
                             have q1276 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q606 q1275 q1272
                             have q1277 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q748 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1266)) RankCircuits.Cash.Proof.Kind.eq q1276
                             have q1278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q744) rfl
                             have q1279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q1266) rfl
                             have q1280 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1278 q1279 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q1281 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q709 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1282 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q709 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1283 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1178)
                             have q1284 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1282 q1283
                             have q1285 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q705 q1177 q154 q1281 q1284
                             have q1286 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q1178 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1287 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q709) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1178) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q709)
                               (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1178) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1282 q1286 q78
                             have q1288 := RankCircuits.Cash.L.negD _ _ 4 q1287 (RankCircuits.Cash.L.packD _ _ q1285)
                             have q1289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q709) rfl
                             have q1290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q1178) rfl
                             let q1291 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1178
                             have q1292 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1289 q1290 (@RankCircuits.Cash.Proof.aj ℝ q3 q710 q1291)
                             have q1293 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q606 q1292 q1288
                             have q1294 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q710 q1291) RankCircuits.Cash.Proof.Kind.eq q1293
                             have q1295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨81920, 0, 0⟩) (⟨81920, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q709) rfl
                             have q1296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨81920, 0, 0⟩) (⟨0, 40960, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q1178) rfl
                             let q1297 := RankCircuits.Cash.Proof.leaf ⟨81920, 0, 0⟩ q709
                             let q1298 := RankCircuits.Cash.Proof.leaf ⟨0, 40960, 0⟩ q1178
                             have q1299 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1295 q1296 (@RankCircuits.Cash.Proof.aj ℝ q3 q1297 q1298)
                             have q1300 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q1266 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1301 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q1266 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1302 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q833)
                             have q1303 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1301 q1302
                             have q1304 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1263 q832 q60 q1300 q1303
                             have q1305 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q833 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1306 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1266) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q833) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1266)
                               (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q833) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1301 q1305 q78
                             have q1307 := RankCircuits.Cash.L.negD _ _ 4 q1306 (RankCircuits.Cash.L.packD _ _ q1304)
                             have q1308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q1266) rfl
                             have q1309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q833) rfl
                             let q1310 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q833
                             have q1311 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1308 q1309 (@RankCircuits.Cash.Proof.aj ℝ q3 q1267 q1310)
                             have q1312 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q606 q1311 q1307
                             have q1313 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q1267 q1310) RankCircuits.Cash.Proof.Kind.eq q1312
                             have q1314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q1266) rfl
                             have q1315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q833) rfl
                             let q1316 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q833
                             have q1317 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q1266) q1316
                             have q1318 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1314 q1315 q1317
                             have q1319 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1294 q1299) (RankCircuits.Cash.Proof.heqMul _ _ _ q1313 q1318) (@RankCircuits.Cash.Proof.left1 ℝ _ q1297 q1298 _ _ _
                               (@RankCircuits.Cash.Proof.right1 ℝ _ _ q1316 q1298 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1298 q1316) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1297 _))
                             have q1320 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1277 q1280) q1319 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1297 _ _ _ _
                               (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1297) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1266 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q1321 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1257 q1262) q1320 (@RankCircuits.Cash.Proof.both ℝ _ q1260 q1261 _ _ _ _ _
                               (@RankCircuits.Cash.Proof.aj ℝ _ q1260 _) (@RankCircuits.Cash.Proof.aj ℝ _ q1261 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q1322 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q4))
                             have q1323 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q109 _ _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q118 q109 q115 q486)
                               (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q328 _ q257 q753) (@RankCircuits.Cash.Proof.aj ℝ _ q109 _)) q1322
                             have q1324 := RankCircuits.Cash.L.negD _ _ 4 (@RankCircuits.Cash.Proof.both ℝ _ q109 _ q118 q328 _ _ _ q119 q329 q78) (RankCircuits.Cash.L.packD _ _ q1323)
                             have q1325 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q118 q328) RankCircuits.Cash.Proof.Kind.eq q1324
                             have q1326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 100, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q108) rfl
                             have q1327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 100, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q255) rfl
                             have q1328 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1326 q1327 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q1329 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1321 (RankCircuits.Cash.Proof.heqMul _ _ _ q1325 q1328) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                               (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q1330 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q10))
                             have q1331 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q976 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             let q1332 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q976
                             have q1333 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Real.log q11) q1332 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q976) q974 q1331
                             have q1334 := @RankCircuits.Cash.Proof.aj ℝ q3 q599 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q976)
                             have q1335 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q586 q593) q1333 q1334
                             have q1336 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q1335 q1330
                             have q1337 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q976 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q1338 := @RankCircuits.Cash.Proof.both ℝ _ q599 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q976) q549 q1332 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q590 q1337 q78
                             have q1339 := RankCircuits.Cash.L.negD _ _ 4 q1338 (RankCircuits.Cash.L.packD _ _ q1336)
                             have q1340 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q549 q1332) RankCircuits.Cash.Proof.Kind.eq q1339
                             have q1341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q548) rfl
                             have q1342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q976) rfl
                             let q1343 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q548
                             have q1344 := @RankCircuits.Cash.Proof.aj ℝ q3 q1343 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q976)
                             have q1345 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1341 q1342 q1344
                             have q1346 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q477 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1347 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q477 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1348 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q437)
                             have q1349 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1347 q1348
                             have q1350 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q479 q435 q166 q1346 q1349
                             have q1351 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q437 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1352 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q477) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q437) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q477)
                               (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q437) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1347 q1351 q78
                             have q1353 := RankCircuits.Cash.L.negD _ _ 4 q1352 (RankCircuits.Cash.L.packD _ _ q1350)
                             have q1354 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q477) rfl
                             have q1355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q437) rfl
                             let q1356 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q437
                             have q1357 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1354 q1355 (@RankCircuits.Cash.Proof.aj ℝ q3 q481 q1356)
                             have q1358 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q606 q1357 q1353
                             have q1359 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q481 q1356) RankCircuits.Cash.Proof.Kind.eq q1358
                             have q1360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨655360, 0, 0⟩) (⟨655360, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q477) rfl
                             have q1361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨655360, 0, 0⟩) (⟨0, 327680, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q437) rfl
                             let q1362 := RankCircuits.Cash.Proof.leaf ⟨655360, 0, 0⟩ q477
                             let q1363 := RankCircuits.Cash.Proof.leaf ⟨0, 327680, 0⟩ q437
                             have q1364 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1360 q1361 (@RankCircuits.Cash.Proof.aj ℝ q3 q1362 q1363)
                             let q1366 := RankCircuits.Cash.Proof.node q860 (RankCircuits.Cash.Proof.node q1332 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q846))
                             have q1367 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q859 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q1368 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q846)
                             have q1369 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1337 q1368
                             have q1370 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1367 q1369 q1368
                             have q1371 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q855 q975 q845 q23 (@RankCircuits.Cash.Proof.aj ℝ q3 q860 q1332) q1370
                             have q1372 := @RankCircuits.Cash.L.weaken ℝ _ q22 1 3 rfl (RankCircuits.Cash.L.refute _ _ q53)
                             have q1373 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q859 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1374 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q846 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q1375 := @RankCircuits.Cash.Proof.both ℝ _ q1332 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q846) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q976) (RankCircuits.Cash.Proof.leaf
                               ⟨1, 0, 0⟩ q846) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1331 q1374 q78
                             have q1376 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1373 q1375 q78
                             have q1378 := fun (q1365 : RankCircuits.Cash.L.D q1366 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1371 q1372 (RankCircuits.Cash.L.negD _ _ _ q1376 q1365)
                             have q1379 := @RankCircuits.Cash.L.unpackD ℝ q3 q1366 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1378)
                             have q1380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q859) rfl
                             have q1381 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q976) rfl
                             have q1382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q846) (@Eq.refl Bool true)
                             let q1383 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q976
                             let q1384 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q846
                             have q1385 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1381 q1382 (@RankCircuits.Cash.Proof.aj ℝ q3 q1383 q1384)
                             let q1386 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q859
                             have q1387 := @RankCircuits.Cash.Proof.aj ℝ q3 q1386 (RankCircuits.Cash.Proof.node q1383 q1384)
                             have q1388 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1380 q1385 q1387
                             have q1389 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1359 q1364) (RankCircuits.Cash.Proof.heqMul _ _ _ q1379 q1388)
                               (@RankCircuits.Cash.Proof.both ℝ _ q1362 q1363 q1386 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1362 q1386) (@RankCircuits.Cash.Proof.right1 ℝ _ q1383 q1384 q1363 _ _
                               (@RankCircuits.Cash.Proof.aj ℝ _ q1363 q1384) (@RankCircuits.Cash.Proof.aj ℝ _ q1383 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             let q1390 := RankCircuits.Cash.Proof.node q1362 q1343
                             have q1391 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q1343 q1362) (@RankCircuits.Cash.Proof.aj ℝ q3 q1390 q1386)
                             have q1392 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q976 (⟨10, 0, 0⟩) (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) rfl
                             let q1393 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q976
                             let q1394 := RankCircuits.Cash.Proof.node q1363 q1384
                             have q1395 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1392 (@RankCircuits.Cash.Proof.aj ℝ q3 q1393 q1394)
                             let q1396 := RankCircuits.Cash.Proof.node q1393 q1394
                             have q1397 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q1390 q1386) q1396
                             have q1398 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1391 q1395 q1397
                             have q1399 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1340 q1345) q1389 q1398
                             have q1400 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q104 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1401 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q104 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1402 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q394)
                             have q1403 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1401 q1402
                             have q1404 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q112 q392 q571 q1400 q1403
                             have q1405 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q394 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1406 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q104) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q394) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q104)
                               (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q394) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1401 q1405 q78
                             have q1407 := RankCircuits.Cash.L.negD _ _ 4 q1406 (RankCircuits.Cash.L.packD _ _ q1404)
                             have q1408 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q104) rfl
                             have q1409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q394) rfl
                             let q1410 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q394
                             have q1411 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1408 q1409 (@RankCircuits.Cash.Proof.aj ℝ q3 q105 q1410)
                             have q1412 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q606 q1411 q1407
                             have q1413 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q105 q1410) RankCircuits.Cash.Proof.Kind.eq q1412
                             have q1414 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨640, 0, 0⟩) (⟨640, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q104) rfl
                             have q1415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨640, 0, 0⟩) (⟨0, 320, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q394) rfl
                             let q1416 := RankCircuits.Cash.Proof.leaf ⟨640, 0, 0⟩ q104
                             let q1417 := RankCircuits.Cash.Proof.leaf ⟨0, 320, 0⟩ q394
                             have q1418 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1414 q1415 (@RankCircuits.Cash.Proof.aj ℝ q3 q1416 q1417)
                             have q1419 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q1124 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1420 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q1124 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q1421 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q291)
                             have q1422 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1420 q1421
                             have q1423 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1129 q289 q135 q1419 q1422
                             have q1424 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q291 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q1425 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1124) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q291) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1124)
                               (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q291) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1420 q1424 q78
                             have q1426 := RankCircuits.Cash.L.negD _ _ 4 q1425 (RankCircuits.Cash.L.packD _ _ q1423)
                             have q1427 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q1124) rfl
                             have q1428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q291) rfl
                             let q1429 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q291
                             have q1430 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1427 q1428 (@RankCircuits.Cash.Proof.aj ℝ q3 q1131 q1429)
                             have q1431 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q606 q1430 q1426
                             have q1432 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q1131 q1429) RankCircuits.Cash.Proof.Kind.eq q1431
                             have q1433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5120, 0, 0⟩) (⟨5120, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q1124) rfl
                             have q1434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨5120, 0, 0⟩) (⟨0, 2560, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q291) rfl
                             let q1435 := RankCircuits.Cash.Proof.leaf ⟨5120, 0, 0⟩ q1124
                             let q1436 := RankCircuits.Cash.Proof.leaf ⟨0, 2560, 0⟩ q291
                             have q1437 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1433 q1434 (@RankCircuits.Cash.Proof.aj ℝ q3 q1435 q1436)
                             have q1438 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1413 q1418) (RankCircuits.Cash.Proof.heqMul _ _ _ q1432 q1437) (@RankCircuits.Cash.Proof.left1 ℝ _ q1416 q1417 _ _ _
                               (@RankCircuits.Cash.Proof.right1 ℝ _ q1435 q1436 q1417 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1417 q1436) (@RankCircuits.Cash.Proof.aj ℝ _ q1435 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1416 _))
                             have q1439 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1399 q1438 (@RankCircuits.Cash.Proof.both ℝ _ _ q1396 q1416 _ _ _ _
                               (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1416) (@RankCircuits.Cash.Proof.right1 ℝ _ q1435 _ q1396 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1396 _) (@RankCircuits.Cash.Proof.aj ℝ _ q1435 _))
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             let q1440 := RankCircuits.Cash.Proof.node q1297 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q744)
                             let q1441 := RankCircuits.Cash.Proof.node q1440 q1386
                             have q1442 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q1440 q1386) (@RankCircuits.Cash.Proof.aj ℝ q3 q1390 q1441)
                             let q1443 := RankCircuits.Cash.Proof.node q1416 q1260
                             let q1444 := RankCircuits.Cash.Proof.node q1390 q1441
                             have q1445 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q1260 q1416) q1442 (@RankCircuits.Cash.Proof.aj ℝ q3 q1443 q1444)
                             let q1446 := RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ q108
                             let q1447 := RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ q255
                             let q1448 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1261 (RankCircuits.Cash.Proof.node q1298 q1316)) q1447
                             let q1449 := RankCircuits.Cash.Proof.node q1417 q1436
                             let q1450 := RankCircuits.Cash.Proof.node q1396 q1449
                             let q1451 := RankCircuits.Cash.Proof.node q1446 q1435
                             let q1452 := RankCircuits.Cash.Proof.node q1448 q1450
                             have q1453 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q1446 q1435) (@RankCircuits.Cash.Proof.aj ℝ q3 q1448 q1450) (@RankCircuits.Cash.Proof.aj ℝ q3 q1451 q1452)
                             have q1454 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q1443 q1444) (RankCircuits.Cash.Proof.node q1451 q1452)
                             have q1455 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1445 q1453 q1454
                             have q1456 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1329 q1439 q1455
                             have q1457 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q108 (⟨0, 1966620, 0⟩) (⟨0, 100, 0⟩) (⟨0, 1966720, 0⟩) rfl
                             have q1458 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q1124 (⟨0, 5120, 0⟩) (⟨5120, 0, 0⟩) rfl
                             have q1459 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1457 q1458 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                             let q1460 := RankCircuits.Cash.Proof.leaf ⟨0, 1966720, 0⟩ q108
                             have q1461 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1459 (@RankCircuits.Cash.Proof.aj ℝ q3 q1054 q1460)
                             let q1462 := RankCircuits.Cash.Proof.node q1054 q1460
                             have q1463 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1461 (@RankCircuits.Cash.Proof.aj ℝ q3 q1462 q1212)
                             let q1464 := RankCircuits.Cash.Proof.node q1462 q1212
                             have q1465 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1463 (@RankCircuits.Cash.Proof.aj ℝ q3 q1232 q1464)
                             have q1466 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q1125 (⟨5120, 0, 0⟩) (⟨0, 5120, 0⟩) rfl
                             have q1467 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q1178 (⟨40960, 0, 0⟩) (⟨0, 40960, 0⟩) rfl
                             have q1468 := @RankCircuits.Cash.Proof.right0 ℝ _ q1298 q1316 q1188 RankCircuits.Cash.Proof.z q1316 q1467 (@RankCircuits.Cash.Proof.azl ℝ q3 q1316)
                             have q1469 := @RankCircuits.Cash.Proof.both ℝ _ q1148 q1188 q1261 (RankCircuits.Cash.Proof.node q1298 q1316) RankCircuits.Cash.Proof.z q1316 q1316 q1466 q1468 (@RankCircuits.Cash.Proof.azl ℝ q3 q1316)
                             have q1470 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1469 (@RankCircuits.Cash.Proof.aj ℝ q3 q1316 q1447)
                             have q1471 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q976 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                             have q1472 := @RankCircuits.Cash.Proof.right0 ℝ _ q1393 q1394 q986 RankCircuits.Cash.Proof.z q1394 q1471 (@RankCircuits.Cash.Proof.azl ℝ q3 q1394)
                             let q1473 := RankCircuits.Cash.Proof.node q1394 q1449
                             have q1474 := @RankCircuits.Cash.Proof.right0 ℝ _ q1396 q1449 q986 q1394 q1473 q1472 (@RankCircuits.Cash.Proof.aj ℝ q3 q1394 q1449)
                             let q1475 := RankCircuits.Cash.Proof.node q1316 q1447
                             have q1476 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1470 q1474 (@RankCircuits.Cash.Proof.aj ℝ q3 q1475 q1473)
                             have q1477 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1465 q1476 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q1478 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 42750041994928252371413961, 4464249999⟩ RankCircuits.Cash.Proof.eps) q1416
                             let q1479 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 42750041994928252371413961, 4464249999⟩ RankCircuits.Cash.Proof.eps) q1416
                             have q1480 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1478 (@RankCircuits.Cash.Proof.aj ℝ q3 q1479 q1260)
                             let q1481 := RankCircuits.Cash.Proof.node q1240 q1390
                             have q1482 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q1240 q1390) (@RankCircuits.Cash.Proof.aj ℝ q3 q1481 q1441)
                             let q1483 := RankCircuits.Cash.Proof.node q1479 q1260
                             let q1484 := RankCircuits.Cash.Proof.node q1481 q1441
                             have q1485 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1480 q1482 (@RankCircuits.Cash.Proof.aj ℝ q3 q1483 q1484)
                             have q1486 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q1483 q1484) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1232 q1464) (RankCircuits.Cash.Proof.node q1475 q1473))
                             have q1487 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1485 q1477 q1486
                             have q1488 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1245 q1456 q1487
                             have q1489 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q244 (⟨0, 10240, 0⟩) (⟨10240, 0, 0⟩) rfl
                             have q1490 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨42750041994928252371413961, 0, 4464249999⟩) (⟨0, 42750041994928252371413961, 4464249999⟩) rfl
                             have q1491 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q104 (⟨0, 640, 0⟩) (⟨640, 0, 0⟩) rfl
                             have q1492 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨42750041994928252371413961, 0, 4464249999⟩ RankCircuits.Cash.Proof.eps) q232 (RankCircuits.Cash.Proof.leaf
                               ⟨0, 42750041994928252371413961, 4464249999⟩ RankCircuits.Cash.Proof.eps) q1416 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1490 q1491 q78
                             have q1493 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1492 q1489 q78
                             have q1494 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q477 (⟨0, 655360, 0⟩) (⟨655360, 0, 0⟩) rfl
                             have q1495 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q548 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                             have q1496 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q548) q623 q1343 RankCircuits.Cash.Proof.z q623 q1495 (@RankCircuits.Cash.Proof.azl ℝ q3 q623)
                             have q1497 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1494 q1496 (@RankCircuits.Cash.Proof.azl ℝ q3 q623)
                             have q1498 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q440 (⟨0, 163840, 0⟩) (⟨163840, 0, 0⟩) rfl
                             have q1499 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨9999900, 0, 0⟩) (⟨0, 9999900, 0⟩) rfl
                             have q1500 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1498 q1499 q78
                             have q1501 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1500 q1497 (@RankCircuits.Cash.Proof.azl ℝ q3 q623)
                             have q1502 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q859 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                             have q1503 := @RankCircuits.Cash.Proof.left1 ℝ _ q849 q866 q1386 RankCircuits.Cash.Proof.z q849 q1502 (@RankCircuits.Cash.Proof.azr ℝ q3 q849)
                             have q1504 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q709 (⟨0, 81920, 0⟩) (⟨81920, 0, 0⟩) rfl
                             have q1505 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q744 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                             have q1506 := @RankCircuits.Cash.Proof.both ℝ _ q716 q765 q1297 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q744) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1504 q1505 q78
                             have q1507 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1506 q1503 (@RankCircuits.Cash.Proof.azl ℝ q3 q849)
                             have q1508 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1501 q1507 (@RankCircuits.Cash.Proof.aj ℝ q3 q623 q849)
                             have q1509 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.node q623 q849)
                             have q1510 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1493 q1508 q1509
                             have q1511 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q856 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                             have q1512 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q706 (⟨163840, 0, 0⟩) (⟨0, 163840, 0⟩) rfl
                             have q1513 := @RankCircuits.Cash.Proof.both ℝ _ q867 q717 q985 q1020 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1511 q1512 q78
                             have q1514 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q524 (⟨2621440, 0, 0⟩) (⟨0, 2621440, 0⟩) rfl
                             have q1515 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q108 (⟨1966720, 0, 0⟩) (⟨0, 1966720, 0⟩) rfl
                             have q1516 := @RankCircuits.Cash.Proof.both ℝ _ q535 q954 q1054 q1460 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1514 q1515 q78
                             have q1517 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q241 (⟨20480, 0, 0⟩) (⟨0, 20480, 0⟩) rfl
                             have q1518 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 246701093463395010000, 17856⟩) (⟨246701093463395010000, 0, 17856⟩) rfl
                             have q1519 := @RankCircuits.Cash.Proof.both ℝ _ q252 (RankCircuits.Cash.Proof.leaf ⟨0, 246701093463395010000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1187 (RankCircuits.Cash.Proof.leaf ⟨246701093463395010000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                               (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1517 q1518 q78
                             have q1520 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1516 q1519 q78
                             have q1521 := @RankCircuits.Cash.Proof.both ℝ _ q878 q962 q1232 q1464 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1513 q1520 q78
                             have q1522 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q833 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                             have q1523 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q255 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                             have q1524 := @RankCircuits.Cash.Proof.both ℝ _ q842 q965 q1316 q1447 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1522 q1523 q78
                             have q1525 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q437 (⟨327680, 0, 0⟩) (⟨0, 327680, 0⟩) rfl
                             have q1526 := @RankCircuits.Cash.Proof.both ℝ _ q448 q881 q1363 q1384 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1525 q848 q78
                             have q1527 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q394 (⟨320, 0, 0⟩) (⟨0, 320, 0⟩) rfl
                             have q1528 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q291 (⟨2560, 0, 0⟩) (⟨0, 2560, 0⟩) rfl
                             have q1529 := @RankCircuits.Cash.Proof.both ℝ _ q405 q302 q1417 q1436 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1527 q1528 q78
                             have q1530 := @RankCircuits.Cash.Proof.both ℝ _ q922 q416 q1394 q1449 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1526 q1529 q78
                             have q1531 := @RankCircuits.Cash.Proof.both ℝ _ q967 q968 q1475 q1473 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1524 q1530 q78
                             have q1532 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1521 q1531 q78
                             have q1533 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1510 q1532 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                             have q1534 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q973 q1488 q1533
                             have q1536 := fun (q1 : ¬t e ≤ P e) => have q75 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q74 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                               have q80 := (RankCircuits.Cash.L.negD _ _ 1 q79 (RankCircuits.Cash.L.packD _ _ q75) :); have q84 := (fun (q2 : RankCircuits.Cash.L.D q15 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q16 q17
                               (@RankCircuits.Cash.Proof.left0 ℝ _ _ q7 q13 _ q7 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ q7)) (@RankCircuits.Cash.Proof.left1 ℝ _ q9 _ _ _ q9
                               (@RankCircuits.Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q9)) _ _ 1 _ (@RankCircuits.Cash.L.topD ℝ q3 q7) (RankCircuits.Cash.L.refute _ _ q55)
                               (RankCircuits.Cash.L.negD _ _ 2 q82 q80) q2 rfl :); have q85 := (@RankCircuits.Cash.L.unpackD ℝ q3 q15 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q84) :);
                               have q1535 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q85 q1534 (@RankCircuits.Cash.Proof.both ℝ _ q9 _ q623 q849 _ _ _ q612 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q14 _ _
                               (@Eq.refl Bool true)) q78) :); (RankCircuits.Cash.Proof.hfalse q1535 :)
                             exact Classical.byContradiction q1536)
  w_pos := by
    rintro (_|i)
    · exact (spec_ok e).h_pos
    · exact mul_pos (trim40 e) (T.side_pos i)
  C_none _ := rfl
  D_none := rfl
  w_none := rfl
  Rx_pos := over_pos _
  Ry_pos := over_pos _
  radius_x _ _ hp := xrad hp
  radius_y _ hp := yrad hp
  χ_y p hp := by
    change |(δ e)⁻¹ * p none - 1| ≤ h e / 8
    rw [mul_comm, ← div_eq_mul_inv]
    exact ylevel hp
  vert_y _ hp := (yhigh hp).trans (mul_le_mul_of_nonneg_right
    (show h e / 8 ≤ q e by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                            let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                            have q4 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 17856⟩) rfl
                            have q5 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                            have q6 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                            have q7 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                            have q8 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨15625, 0, 0⟩) rfl
                            have q9 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q9 rfl
                            have q11 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q11 (@Eq.refl Bool true)
                            have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                            have q14 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            have q15 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q5 q6 q7 q8 q10 q12 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q13 q14) (@Eq.refl Bool true)
                            have q16 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q16 rfl
                            have q18 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q18 (@Eq.refl Bool true)
                            have q20 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            have q21 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q19 q17 q20
                            have q22 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q4 q21 (RankCircuits.Cash.L.packD _ _ q15)
                            have q23 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q22
                            have q24 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                            have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q26 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                            have q27 := RankCircuits.Cash.L.log2Upper _ _ q5 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q25 q26)
                            have q28 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                            have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q28 rfl
                            have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q16 rfl
                            have q31 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q29 q30 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q32 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q24 q31 (RankCircuits.Cash.L.packD _ _ q27)
                            have q33 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                              (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q32
                            have q34 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨3420020588473803730779597531, 0, 3571382142999999999⟩) rfl
                            have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3420020588473803730779597531, 0, 3571382142999999999⟩) (⟨3420020588473803730779597531, 0, 3571382142999999999⟩) q28 rfl
                            have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨3420020588473803730779597531, 0, 3571382142999999999⟩) (⟨0, 49340466755319367749, 35713821429⟩) q16 rfl
                            have q37 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q35 q36 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q38 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q33 q34 q37
                            let q39 := e.s
                            have q40 := RankCircuits.Cash.Proof.preB q39 _ _ _ 62500 62500 q28
                            have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                            have q42 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 62500 RankCircuits.Cash.Proof.eps))
                            let q43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 125000 RankCircuits.Cash.Proof.eps)
                            have q44 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q43
                            let q45 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 62500 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                            have q46 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q45 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q45 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            let q48 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q43) 1 RankCircuits.Cash.Proof.eps
                            let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48
                            have q50 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q47 (@RankCircuits.Cash.Proof.azr ℝ q3 q49)
                            have q51 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q42 q44 q41 q46 q50
                            have q52 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q51)
                            have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 999994⟩) (⟨0, 8, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q48) (@Eq.refl Bool true)
                            have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 999994⟩) (⟨16, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q45) (@Eq.refl Bool true)
                            let q55 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 999994⟩ q48
                            let q56 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 999994⟩ q45
                            have q57 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@RankCircuits.Cash.Proof.aj ℝ q3 q55 q56)
                            let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 3 RankCircuits.Cash.Proof.eps)
                            let q60 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q59) 1 RankCircuits.Cash.Proof.eps
                            let q61 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q60
                            let q62 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 2 RankCircuits.Cash.Proof.eps)
                            let q63 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q62) 1 RankCircuits.Cash.Proof.eps
                            let q64 := RankCircuits.Cash.Proof.pre q39 1 RankCircuits.Cash.Proof.eps
                            let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q64
                            let q66 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q65) 1 RankCircuits.Cash.Proof.eps
                            let q67 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q66
                            let q68 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q61 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q63)) q67
                            have q69 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q62
                            have q70 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q65
                            have q71 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q59
                            have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 2 1 q28) rfl
                            let q73 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q63
                            let q74 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q66
                            have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q77 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q76 (@RankCircuits.Cash.Proof.azr ℝ q3 q61)
                            have q78 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q77 q75 (@RankCircuits.Cash.Proof.azr ℝ q3 q61)
                            have q79 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q69 q70 q71 q72 (@RankCircuits.Cash.Proof.aj ℝ q3 q73 q74) q78
                            have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 1 1 q28) rfl
                            have q83 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                            have q84 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q83
                            have q85 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q39) q84 (@RankCircuits.Cash.Proof.azr ℝ q3 q65)
                            have q86 := And.right (And.right (And.right (And.right (eps_small e))))
                            have q87 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q85 q86
                            have q89 := fun (q81 : RankCircuits.Cash.L.D q62 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q82 1 1 _ (RankCircuits.Cash.L.packD _ _ q87) (RankCircuits.Cash.L.packD _ _ q87) q81 rfl
                            have q91 := fun (q80 : RankCircuits.Cash.L.D q59 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q72 _ 1 _ (RankCircuits.Cash.L.refute _ _ q89) (RankCircuits.Cash.L.packD _ _ q87) q80 rfl
                            have q92 := @RankCircuits.Cash.L.weaken ℝ _ q59 1 3 rfl (RankCircuits.Cash.L.refute _ _ q91)
                            have q93 := fun (q58 : RankCircuits.Cash.L.D q68 3) => RankCircuits.Cash.L.orClash _ _ _ _ q79 q92 q58
                            have q94 := @RankCircuits.Cash.L.unpackD ℝ q3 q68 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q93)
                            have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 262144, 999994⟩) (⟨262144, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q66) rfl
                            have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 262144, 999994⟩) (⟨0, 262144, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q60) (@Eq.refl Bool true)
                            have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 262144, 999994⟩) (⟨262144, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q63) rfl
                            let q98 := RankCircuits.Cash.Proof.leaf ⟨0, 262144, 999994⟩ q60
                            let q99 := RankCircuits.Cash.Proof.leaf ⟨262144, 0, 999994⟩ q63
                            have q100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@RankCircuits.Cash.Proof.aj ℝ q3 q98 q99)
                            let q101 := RankCircuits.Cash.Proof.leaf ⟨262144, 0, 999994⟩ q66
                            have q102 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q98 q99) q101
                            have q103 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q100 q95 q102
                            have q104 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q52 q57) (RankCircuits.Cash.Proof.heqMul _ _ _ q94 q103) (@RankCircuits.Cash.Proof.both ℝ _ q55 q56 _ q101 _ _ _
                              (@RankCircuits.Cash.Proof.right0 ℝ _ q98 q99 q55 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q55 q98) (@RankCircuits.Cash.Proof.aj ℝ _ _ q99)) (@RankCircuits.Cash.Proof.aj ℝ _ q56 q101)
                              (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            have q105 := RankCircuits.Cash.Proof.preB q39 _ _ _ 976 976 q28
                            have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
                            let q107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 976 RankCircuits.Cash.Proof.eps)
                            have q108 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q107
                            let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 1952 RankCircuits.Cash.Proof.eps)
                            have q110 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q109
                            let q111 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q107) 1 RankCircuits.Cash.Proof.eps
                            have q112 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q111 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q111 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            let q114 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q109) 1 RankCircuits.Cash.Proof.eps
                            let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114
                            have q116 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q113 (@RankCircuits.Cash.Proof.azr ℝ q3 q115)
                            have q117 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q108 q110 q106 q112 q116
                            have q118 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q117)
                            have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 999994⟩) (⟨0, 512, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q114) (@Eq.refl Bool true)
                            have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 512, 999994⟩) (⟨1024, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q111) (@Eq.refl Bool true)
                            let q121 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 999994⟩ q114
                            let q122 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 999994⟩ q111
                            have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q119 q120 (@RankCircuits.Cash.Proof.aj ℝ q3 q121 q122)
                            have q124 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q104 (RankCircuits.Cash.Proof.heqMul _ _ _ q118 q123) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                              (@RankCircuits.Cash.Proof.both ℝ _ _ q99 q121 q122 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q121) (@RankCircuits.Cash.Proof.aj ℝ _ q99 q122) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                              (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            have q125 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                            have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                            have q127 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            have q128 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q126 q127
                            have q129 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q5 q128)
                            have q130 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q131 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q126 q130 q83
                            have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q28 rfl
                            have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q16 rfl
                            have q134 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q132 q133 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q135 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q125 q134 (RankCircuits.Cash.L.negD _ _ 1 q131 q129)
                            have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q137 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                            have q138 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q136 q137 q83
                            have q139 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                              (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                              (RankCircuits.Cash.L.negD _ _ _ q138 q135)
                            have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3420020588473803730779597531, 0, 3571382142999999999⟩) (⟨0, 3420020588473803730779597531, 3571382142999999999⟩) q28 rfl
                            have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨3420020588473803730779597531, 0, 3571382142999999999⟩) (⟨98680934934303670709, 0, 71427642859⟩) q16 rfl
                            have q142 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q140 q141 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q143 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q139 q34 q142
                            have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 30 30 q28) rfl
                            let q145 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 30 RankCircuits.Cash.Proof.eps)
                            have q146 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q145
                            let q147 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 60 RankCircuits.Cash.Proof.eps)
                            have q148 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q147
                            let q149 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q145) 1 RankCircuits.Cash.Proof.eps
                            have q150 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q149 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q151 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q149 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            let q152 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q147) 1 RankCircuits.Cash.Proof.eps
                            let q153 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q152
                            have q154 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q151 (@RankCircuits.Cash.Proof.azr ℝ q3 q153)
                            have q155 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q146 q148 q144 q150 q154
                            have q156 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q155)
                            have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16384, 999994⟩) (⟨0, 16384, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q152) (@Eq.refl Bool true)
                            have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16384, 999994⟩) (⟨32768, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q149) (@Eq.refl Bool true)
                            let q159 := RankCircuits.Cash.Proof.leaf ⟨0, 16384, 999994⟩ q152
                            have q160 := @RankCircuits.Cash.Proof.aj ℝ q3 q159 (RankCircuits.Cash.Proof.leaf ⟨32768, 0, 999994⟩ q149)
                            have q161 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q157 q158 q160
                            have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 15 15 q28) rfl
                            let q163 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 15 RankCircuits.Cash.Proof.eps)
                            have q164 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q163
                            let q165 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q163) 1 RankCircuits.Cash.Proof.eps
                            have q166 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q165 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q165 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q168 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q149)
                            have q169 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q167 q168
                            have q170 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q164 q146 q162 q166 q169
                            have q171 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q170)
                            have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32768, 999994⟩) (⟨0, 32768, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q149) rfl
                            have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 32768, 999994⟩) (⟨65536, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q165) (@Eq.refl Bool true)
                            let q174 := RankCircuits.Cash.Proof.leaf ⟨65536, 0, 999994⟩ q165
                            have q175 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 32768, 999994⟩ q149) q174
                            have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q172 q173 q175
                            have q177 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q156 q161) (RankCircuits.Cash.Proof.heqMul _ _ _ q171 q176) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q174 _ q159 _
                              (@RankCircuits.Cash.Proof.left1 ℝ _ q159 _ _ _ q159 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q149 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q159)) (@RankCircuits.Cash.Proof.aj ℝ _ q159 q174))
                            have q178 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q143 q177 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                              (@RankCircuits.Cash.Proof.right0 ℝ _ q159 q174 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q159) (@RankCircuits.Cash.Proof.aj ℝ _ _ q174)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            let q179 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q55 q98) q121
                            let q180 := RankCircuits.Cash.Proof.node q179 q159
                            have q181 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 3420020588473803730779597531, 3571382142999999999⟩ RankCircuits.Cash.Proof.eps) q180
                            have q182 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q179 q159) q181
                            let q183 := RankCircuits.Cash.Proof.node q122 q174
                            have q184 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q122 q174) (@RankCircuits.Cash.Proof.aj ℝ q3 q99 q183)
                            let q185 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3420020588473803730779597531, 3571382142999999999⟩ RankCircuits.Cash.Proof.eps) q180
                            let q186 := RankCircuits.Cash.Proof.node q99 q183
                            have q187 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q182 q184 (@RankCircuits.Cash.Proof.aj ℝ q3 q185 q186)
                            have q188 := @RankCircuits.Cash.Proof.ajs ℝ q3 q101 (RankCircuits.Cash.Proof.leaf ⟨98680934934303670709, 0, 71427642859⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            let q189 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨98680934934303670709, 0, 71427642859⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q101
                            have q190 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q188 (@RankCircuits.Cash.Proof.aj ℝ q3 q56 q189)
                            have q191 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q185 q186) (RankCircuits.Cash.Proof.node q56 q189)
                            have q192 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q187 q190 q191
                            have q193 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q124 q178 q192
                            have q194 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨3420020588473803730779597531, 0, 3571382142999999999⟩) (⟨0, 3420020588473803730779597531, 3571382142999999999⟩) rfl
                            have q195 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 3420020588473803730779597531, 3571382142999999999⟩ RankCircuits.Cash.Proof.eps) q180 (RankCircuits.Cash.Proof.leaf
                              ⟨3420020588473803730779597531, 0, 3571382142999999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q180 q194 (@RankCircuits.Cash.Proof.azl ℝ q3 q180)
                            have q196 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q195 (@RankCircuits.Cash.Proof.aj ℝ q3 q180 q186)
                            have q197 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨0, 49340466755319367749, 35713821429⟩) (⟨98680934934303670709, 0, 71427642859⟩) (⟨1423664935211, 0, 71427642859⟩) rfl
                            have q198 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1423664935211, 0, 71427642859⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q101
                            have q199 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q197 q198
                            let q200 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1423664935211, 0, 71427642859⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q101
                            have q201 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q199 (@RankCircuits.Cash.Proof.aj ℝ q3 q56 q200)
                            have q202 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q180 q186) (RankCircuits.Cash.Proof.node q56 q200)
                            have q203 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q196 q201 q202
                            have q204 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q38 q193 q203
                            have q205 := RankCircuits.Cash.Proof.preB q39 _ _ _ 3906 3906 q28
                            have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q205 rfl
                            let q207 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 3906 RankCircuits.Cash.Proof.eps)
                            have q208 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q207
                            let q209 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 7812 RankCircuits.Cash.Proof.eps)
                            have q210 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q209
                            let q211 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q207) 1 RankCircuits.Cash.Proof.eps
                            have q212 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q211 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q213 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q211 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            let q214 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q209) 1 RankCircuits.Cash.Proof.eps
                            let q215 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q214
                            have q216 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q213 (@RankCircuits.Cash.Proof.azr ℝ q3 q215)
                            have q217 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q208 q210 q206 q212 q216
                            have q218 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q217)
                            have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 999994⟩) (⟨0, 128, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q214) (@Eq.refl Bool true)
                            have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 128, 999994⟩) (⟨256, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q211) (@Eq.refl Bool true)
                            let q221 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 999994⟩ q214
                            let q222 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 999994⟩ q211
                            have q223 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q219 q220 (@RankCircuits.Cash.Proof.aj ℝ q3 q221 q222)
                            have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 10 10 q28) rfl
                            let q225 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 10 RankCircuits.Cash.Proof.eps)
                            have q226 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q225
                            let q227 := RankCircuits.Cash.Proof.pre q39 20 RankCircuits.Cash.Proof.eps
                            let q228 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q227
                            have q229 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q228
                            let q230 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q225) 1 RankCircuits.Cash.Proof.eps
                            have q231 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q230 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q232 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q230 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            let q233 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q228) 1 RankCircuits.Cash.Proof.eps
                            let q234 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q233
                            have q235 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q232 (@RankCircuits.Cash.Proof.azr ℝ q3 q234)
                            have q236 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q226 q229 q224 q231 q235
                            have q237 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q236)
                            have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3999979⟩) (⟨1, 0, 3999979⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q233) rfl
                            have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 3999979⟩) (⟨0, 1, 1999989⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q230) (@Eq.refl Bool true)
                            let q240 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3999979⟩ q233
                            let q241 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1999989⟩ q230
                            have q242 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q238 q239 (@RankCircuits.Cash.Proof.aj ℝ q3 q240 q241)
                            have q243 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q218 q223) (RankCircuits.Cash.Proof.heqMul _ _ _ q237 q242) (@RankCircuits.Cash.Proof.both ℝ _ q221 q222 q240 q241 _ _ _
                              (@RankCircuits.Cash.Proof.aj ℝ _ q221 q240) (@RankCircuits.Cash.Proof.ajs ℝ _ q222 q241) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            let q245 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 1953 RankCircuits.Cash.Proof.eps)
                            let q246 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q245) 1 RankCircuits.Cash.Proof.eps
                            let q247 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q115 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q246)) q74
                            have q248 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q245
                            have q249 := RankCircuits.Cash.Proof.preB q39 _ _ _ 1952 1 q28
                            have q250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q249 rfl
                            have q251 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            let q252 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q246
                            have q253 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q251 (@RankCircuits.Cash.Proof.azl ℝ q3 q252)
                            have q254 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q253 q75 (@RankCircuits.Cash.Proof.azr ℝ q3 q252)
                            have q255 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q110 q70 q248 q250 (@RankCircuits.Cash.Proof.aj ℝ q3 q115 q74) q254
                            have q259 := RankCircuits.Cash.Proof.preB q39 _ _ _ 488 488 q28
                            have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q259 rfl
                            let q262 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 488 RankCircuits.Cash.Proof.eps)
                            have q263 := RankCircuits.Cash.Proof.preB q39 _ _ _ 244 244 q28
                            have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q263 rfl
                            let q266 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 244 RankCircuits.Cash.Proof.eps)
                            have q267 := RankCircuits.Cash.Proof.preB q39 _ _ _ 122 122 q28
                            have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q267 rfl
                            let q270 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 122 RankCircuits.Cash.Proof.eps)
                            have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 61 61 q28) rfl
                            let q273 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 61 RankCircuits.Cash.Proof.eps)
                            have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 60 1 q28) rfl
                            have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 14 1 q28) rfl
                            let q280 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 14 RankCircuits.Cash.Proof.eps)
                            have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 7 7 q28) rfl
                            let q283 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 7 RankCircuits.Cash.Proof.eps)
                            have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 6 1 q28) rfl
                            let q286 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 6 RankCircuits.Cash.Proof.eps)
                            have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 3 3 q28) rfl
                            have q289 := fun (q285 : RankCircuits.Cash.L.D q286 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q287 _ _ _ (RankCircuits.Cash.L.refute _ _ q91) (RankCircuits.Cash.L.refute _ _ q91) q285 rfl
                            have q291 := fun (q282 : RankCircuits.Cash.L.D q283 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q284 _ 1 _ (RankCircuits.Cash.L.refute _ _ q289) (RankCircuits.Cash.L.packD _ _ q87) q282 rfl
                            have q293 := fun (q279 : RankCircuits.Cash.L.D q280 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q281 _ _ _ (RankCircuits.Cash.L.refute _ _ q291) (RankCircuits.Cash.L.refute _ _ q291) q279 rfl
                            have q295 := fun (q277 : RankCircuits.Cash.L.D q163 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q278 _ 1 _ (RankCircuits.Cash.L.refute _ _ q293) (RankCircuits.Cash.L.packD _ _ q87) q277 rfl
                            have q297 := fun (q276 : RankCircuits.Cash.L.D q145 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q162 _ _ _ (RankCircuits.Cash.L.refute _ _ q295) (RankCircuits.Cash.L.refute _ _ q295) q276 rfl
                            have q299 := fun (q275 : RankCircuits.Cash.L.D q147 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q144 _ _ _ (RankCircuits.Cash.L.refute _ _ q297) (RankCircuits.Cash.L.refute _ _ q297) q275 rfl
                            have q301 := fun (q272 : RankCircuits.Cash.L.D q273 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q274 _ 1 _ (RankCircuits.Cash.L.refute _ _ q299) (RankCircuits.Cash.L.packD _ _ q87) q272 rfl
                            have q303 := fun (q269 : RankCircuits.Cash.L.D q270 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q271 _ _ _ (RankCircuits.Cash.L.refute _ _ q301) (RankCircuits.Cash.L.refute _ _ q301) q269 rfl
                            have q305 := fun (q265 : RankCircuits.Cash.L.D q266 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q268 _ _ _ (RankCircuits.Cash.L.refute _ _ q303) (RankCircuits.Cash.L.refute _ _ q303) q265 rfl
                            have q307 := fun (q261 : RankCircuits.Cash.L.D q262 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q264 _ _ _ (RankCircuits.Cash.L.refute _ _ q305) (RankCircuits.Cash.L.refute _ _ q305) q261 rfl
                            have q309 := fun (q258 : RankCircuits.Cash.L.D q107 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q260 _ _ _ (RankCircuits.Cash.L.refute _ _ q307) (RankCircuits.Cash.L.refute _ _ q307) q258 rfl
                            have q311 := fun (q257 : RankCircuits.Cash.L.D q109 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q106 _ _ _ (RankCircuits.Cash.L.refute _ _ q309) (RankCircuits.Cash.L.refute _ _ q309) q257 rfl
                            have q313 := fun (q256 : RankCircuits.Cash.L.D q245 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q250 _ 1 _ (RankCircuits.Cash.L.refute _ _ q311) (RankCircuits.Cash.L.packD _ _ q87) q256 rfl
                            have q314 := @RankCircuits.Cash.L.weaken ℝ _ q245 1 3 rfl (RankCircuits.Cash.L.refute _ _ q313)
                            have q315 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q316 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q317 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q246 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q318 := @RankCircuits.Cash.Proof.both ℝ _ q115 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q246) (RankCircuits.Cash.Proof.leaf
                              ⟨0, 1, 0⟩ q114) q252 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q316 q317 q83
                            have q319 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q318 q315 q83
                            have q321 := fun (q244 : RankCircuits.Cash.L.D q247 3) => RankCircuits.Cash.L.orClash _ _ _ _ q255 q314 (RankCircuits.Cash.L.negD _ _ _ q319 q244)
                            have q322 := @RankCircuits.Cash.L.unpackD ℝ q3 q247 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q321)
                            have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 999994⟩) (⟨512, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q66) rfl
                            have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 999994⟩) (⟨512, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q114) rfl
                            have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 999994⟩) (⟨0, 512, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q246) rfl
                            let q326 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 999994⟩ q114
                            let q327 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 999994⟩ q246
                            have q328 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q324 q325 (@RankCircuits.Cash.Proof.aj ℝ q3 q326 q327)
                            have q329 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q326 q327) (RankCircuits.Cash.Proof.leaf ⟨512, 0, 999994⟩ q66)
                            have q330 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q328 q323 q329
                            have q331 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q266
                            have q332 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q262
                            let q333 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q266) 1 RankCircuits.Cash.Proof.eps
                            have q334 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q333 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q335 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q333 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            let q336 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q262) 1 RankCircuits.Cash.Proof.eps
                            let q337 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q336
                            have q338 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q335 (@RankCircuits.Cash.Proof.azr ℝ q3 q337)
                            have q339 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q331 q332 q264 q334 q338
                            have q340 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q339)
                            have q341 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 999994⟩) (⟨0, 2048, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q336) (@Eq.refl Bool true)
                            have q342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2048, 999994⟩) (⟨4096, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q333) (@Eq.refl Bool true)
                            let q343 := RankCircuits.Cash.Proof.leaf ⟨0, 2048, 999994⟩ q336
                            let q344 := RankCircuits.Cash.Proof.leaf ⟨4096, 0, 999994⟩ q333
                            have q345 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q341 q342 (@RankCircuits.Cash.Proof.aj ℝ q3 q343 q344)
                            have q346 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q322 q330) (RankCircuits.Cash.Proof.heqMul _ _ _ q340 q345) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q343 q344 _ _ _
                              (@RankCircuits.Cash.Proof.left1 ℝ _ q326 q327 q343 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q327 q343) (@RankCircuits.Cash.Proof.aj ℝ _ q326 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q344)
                              (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            have q347 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q66 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q348 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q66 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q349 := @RankCircuits.Cash.Proof.left1 ℝ _ q73 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q66) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q66) RankCircuits.Cash.Proof.z q73 q348
                              (@RankCircuits.Cash.Proof.azr ℝ q3 q73)
                            have q350 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q70 q69 q82 q347 q349
                            have q351 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q350)
                            have q352 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 262142, 999994⟩) (⟨0, 262142, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q63) rfl
                            have q353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 262142, 999994⟩) (⟨524284, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q66) rfl
                            have q354 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q352 q353 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            let q356 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q273) 1 RankCircuits.Cash.Proof.eps
                            let q357 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q153 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q356)) q74
                            have q358 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q273
                            have q359 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q152 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            let q360 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q356
                            have q361 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q359 (@RankCircuits.Cash.Proof.azl ℝ q3 q360)
                            have q362 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q361 q75 (@RankCircuits.Cash.Proof.azr ℝ q3 q360)
                            have q363 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q148 q70 q358 q274 (@RankCircuits.Cash.Proof.aj ℝ q3 q153 q74) q362
                            have q364 := @RankCircuits.Cash.L.weaken ℝ _ q273 1 3 rfl (RankCircuits.Cash.L.refute _ _ q301)
                            have q365 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q366 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q356 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q367 := @RankCircuits.Cash.Proof.both ℝ _ q153 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q356) (RankCircuits.Cash.Proof.leaf
                              ⟨0, 1, 0⟩ q152) q360 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q365 q366 q83
                            have q368 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q367 q315 q83
                            have q370 := fun (q355 : RankCircuits.Cash.L.D q357 3) => RankCircuits.Cash.L.orClash _ _ _ _ q363 q364 (RankCircuits.Cash.L.negD _ _ _ q368 q355)
                            have q371 := @RankCircuits.Cash.L.unpackD ℝ q3 q357 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q370)
                            have q372 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16384, 0, 999994⟩) (⟨16384, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q66) rfl
                            have q373 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16384, 0, 999994⟩) (⟨16384, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q152) rfl
                            have q374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16384, 0, 999994⟩) (⟨0, 16384, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q356) rfl
                            let q375 := RankCircuits.Cash.Proof.leaf ⟨16384, 0, 999994⟩ q152
                            let q376 := RankCircuits.Cash.Proof.leaf ⟨0, 16384, 999994⟩ q356
                            have q377 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q373 q374 (@RankCircuits.Cash.Proof.aj ℝ q3 q375 q376)
                            have q378 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q375 q376) (RankCircuits.Cash.Proof.leaf ⟨16384, 0, 999994⟩ q66)
                            have q379 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q377 q372 q378
                            have q380 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q66 (⟨524284, 0, 999994⟩) (⟨16384, 0, 999994⟩) (⟨540668, 0, 999994⟩) rfl
                            let q381 := RankCircuits.Cash.Proof.leaf ⟨0, 262142, 999994⟩ q63
                            let q382 := RankCircuits.Cash.Proof.node q381 q376
                            have q383 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q381 q376) (@RankCircuits.Cash.Proof.aj ℝ q3 q375 q382)
                            have q384 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q375 q382) (RankCircuits.Cash.Proof.leaf ⟨540668, 0, 999994⟩ q66)
                            have q385 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q383 q380 q384
                            have q386 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q351 q354) (RankCircuits.Cash.Proof.heqMul _ _ _ q371 q379) q385
                            let q387 := RankCircuits.Cash.Proof.node q327 q343
                            let q388 := RankCircuits.Cash.Proof.node q326 q375
                            let q389 := RankCircuits.Cash.Proof.node q387 q382
                            have q390 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q326 q375) (@RankCircuits.Cash.Proof.aj ℝ q3 q387 q382) (@RankCircuits.Cash.Proof.aj ℝ q3 q388 q389)
                            have q391 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q66 (⟨512, 0, 999994⟩) (⟨540668, 0, 999994⟩) (⟨108236, 0, 199998⟩) rfl
                            let q392 := RankCircuits.Cash.Proof.leaf ⟨108236, 0, 199998⟩ q66
                            have q393 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q391 (@RankCircuits.Cash.Proof.aj ℝ q3 q344 q392)
                            have q394 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q388 q389) (RankCircuits.Cash.Proof.node q344 q392)
                            have q395 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q390 q393 q394
                            have q396 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q346 q386 q395
                            have q397 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q243 q396 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                              (@RankCircuits.Cash.Proof.right1 ℝ _ q388 q389 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q389) (@RankCircuits.Cash.Proof.aj ℝ _ q388 _)) (@RankCircuits.Cash.Proof.both ℝ _ q241 q222 q344 q392 _ _ _
                              (@RankCircuits.Cash.Proof.ajs ℝ _ q241 q344) (@RankCircuits.Cash.Proof.ajs ℝ _ q222 q392) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            let q399 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 15625 RankCircuits.Cash.Proof.eps)
                            let q400 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q399) 1 RankCircuits.Cash.Proof.eps
                            let q401 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q400
                            let q402 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 15624 RankCircuits.Cash.Proof.eps)
                            let q403 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q402) 1 RankCircuits.Cash.Proof.eps
                            let q404 := RankCircuits.Cash.Proof.node q401 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q403) q67)
                            have q405 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q402
                            have q406 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q399
                            have q407 := RankCircuits.Cash.Proof.preB q39 _ _ _ 15624 1 q28
                            have q408 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q407 rfl
                            let q409 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q403
                            have q410 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q403 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q411 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q410 q75 q83
                            have q412 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q411 (@RankCircuits.Cash.Proof.azr ℝ q3 q401)
                            have q413 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q405 q70 q406 q408 (@RankCircuits.Cash.Proof.aj ℝ q3 q409 q74) q412
                            have q416 := RankCircuits.Cash.Proof.preB q39 _ _ _ 7812 7812 q28
                            have q417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q416 rfl
                            have q420 := RankCircuits.Cash.Proof.preB q39 _ _ _ 1953 1953 q28
                            have q421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q420 rfl
                            have q423 := fun (q419 : RankCircuits.Cash.L.D q207 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q421 _ _ _ (RankCircuits.Cash.L.refute _ _ q313) (RankCircuits.Cash.L.refute _ _ q313) q419 rfl
                            have q425 := fun (q418 : RankCircuits.Cash.L.D q209 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q206 _ _ _ (RankCircuits.Cash.L.refute _ _ q423) (RankCircuits.Cash.L.refute _ _ q423) q418 rfl
                            have q427 := fun (q415 : RankCircuits.Cash.L.D q402 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q417 _ _ _ (RankCircuits.Cash.L.refute _ _ q425) (RankCircuits.Cash.L.refute _ _ q425) q415 rfl
                            have q429 := fun (q414 : RankCircuits.Cash.L.D q399 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q408 _ 1 _ (RankCircuits.Cash.L.refute _ _ q427) (RankCircuits.Cash.L.packD _ _ q87) q414 rfl
                            have q430 := @RankCircuits.Cash.L.weaken ℝ _ q399 1 3 rfl (RankCircuits.Cash.L.refute _ _ q429)
                            have q432 := fun (q398 : RankCircuits.Cash.L.D q404 3) => RankCircuits.Cash.L.orClash _ _ _ _ q413 q430 q398
                            have q433 := @RankCircuits.Cash.L.unpackD ℝ q3 q404 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q432)
                            have q434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 999994⟩) (⟨0, 64, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q400) (@Eq.refl Bool true)
                            have q435 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 999994⟩) (⟨64, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q403) rfl
                            have q436 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 999994⟩) (⟨64, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q66) rfl
                            have q437 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q435 q436 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            let q438 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 999994⟩ q400
                            let q439 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 999994⟩ q403
                            let q440 := RankCircuits.Cash.Proof.node q439 (RankCircuits.Cash.Proof.leaf ⟨64, 0, 999994⟩ q66)
                            have q441 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q434 q437 (@RankCircuits.Cash.Proof.aj ℝ q3 q438 q440)
                            have q442 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                            have q443 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q336 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q444 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q336 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q445 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q111)
                            have q446 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q444 q445
                            have q447 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q332 q108 q260 q443 q446
                            have q448 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q449 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q336) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q111) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q336)
                              (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q111) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q444 q448 q83
                            have q450 := RankCircuits.Cash.L.negD _ _ 4 q449 (RankCircuits.Cash.L.packD _ _ q447)
                            have q451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q336) rfl
                            have q452 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q111) rfl
                            let q453 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q111
                            have q454 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q451 q452 (@RankCircuits.Cash.Proof.aj ℝ q3 q337 q453)
                            have q455 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q442 q454 q450
                            have q456 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q337 q453) RankCircuits.Cash.Proof.Kind.eq q455
                            have q457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 999994⟩) (⟨2048, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q336) rfl
                            have q458 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2048, 0, 999994⟩) (⟨0, 1024, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q111) rfl
                            let q459 := RankCircuits.Cash.Proof.leaf ⟨2048, 0, 999994⟩ q336
                            let q460 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 999994⟩ q111
                            have q461 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q457 q458 (@RankCircuits.Cash.Proof.aj ℝ q3 q459 q460)
                            have q462 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q286
                            have q463 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q60 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q464 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q60 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            let q465 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q286) 1 RankCircuits.Cash.Proof.eps
                            let q466 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q465
                            have q467 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q464 (@RankCircuits.Cash.Proof.azl ℝ q3 q466)
                            have q468 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q71 q462 q287 q463 q467
                            have q469 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q465 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q470 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q464 q469 q83
                            have q471 := RankCircuits.Cash.L.negD _ _ 4 q470 (RankCircuits.Cash.L.packD _ _ q468)
                            have q472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q60) rfl
                            have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q465) rfl
                            let q474 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q465
                            have q475 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q472 q473 (@RankCircuits.Cash.Proof.aj ℝ q3 q61 q474)
                            have q476 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q442 q475 q471
                            have q477 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q61 q474) RankCircuits.Cash.Proof.Kind.eq q476
                            have q478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨262144, 0, 999994⟩) (⟨262144, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q60) rfl
                            have q479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨262144, 0, 999994⟩) (⟨0, 131072, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q465) rfl
                            let q480 := RankCircuits.Cash.Proof.leaf ⟨262144, 0, 999994⟩ q60
                            let q481 := RankCircuits.Cash.Proof.leaf ⟨0, 131072, 999994⟩ q465
                            have q482 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q478 q479 (@RankCircuits.Cash.Proof.aj ℝ q3 q480 q481)
                            have q483 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q456 q461) (RankCircuits.Cash.Proof.heqMul _ _ _ q477 q482) (@RankCircuits.Cash.Proof.right1 ℝ _ q480 q481 _ _ _
                              (@RankCircuits.Cash.Proof.left1 ℝ _ q459 q460 q481 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q460 q481) (@RankCircuits.Cash.Proof.aj ℝ _ q459 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q480 _))
                            let q484 := RankCircuits.Cash.Proof.node q460 q481
                            let q485 := RankCircuits.Cash.Proof.node q438 q484
                            have q486 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q438 q484) (@RankCircuits.Cash.Proof.aj ℝ q3 q459 q485)
                            let q487 := RankCircuits.Cash.Proof.node q459 q485
                            have q488 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q486 (@RankCircuits.Cash.Proof.aj ℝ q3 q480 q487)
                            have q489 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q480 q487) q440
                            have q490 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q488 q489
                            have q491 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q433 q441) q483 q490
                            let q493 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q165
                            let q494 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q280) 1 RankCircuits.Cash.Proof.eps
                            let q495 := RankCircuits.Cash.Proof.node q493 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q494) q67)
                            have q496 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q280
                            let q497 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q494
                            have q498 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q494 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q499 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q498 q75 q83
                            have q500 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q499 (@RankCircuits.Cash.Proof.azr ℝ q3 q493)
                            have q501 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q496 q70 q164 q278 (@RankCircuits.Cash.Proof.aj ℝ q3 q497 q74) q500
                            have q502 := @RankCircuits.Cash.L.weaken ℝ _ q163 1 3 rfl (RankCircuits.Cash.L.refute _ _ q295)
                            have q504 := fun (q492 : RankCircuits.Cash.L.D q495 3) => RankCircuits.Cash.L.orClash _ _ _ _ q501 q502 q492
                            have q505 := @RankCircuits.Cash.L.unpackD ℝ q3 q495 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q504)
                            have q506 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 65536, 999994⟩) (⟨0, 65536, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q165) rfl
                            have q507 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 65536, 999994⟩) (⟨65536, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q494) rfl
                            have q508 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 65536, 999994⟩) (⟨65536, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q66) rfl
                            have q509 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q507 q508 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            let q510 := RankCircuits.Cash.Proof.leaf ⟨0, 65536, 999994⟩ q165
                            let q511 := RankCircuits.Cash.Proof.leaf ⟨65536, 0, 999994⟩ q494
                            let q512 := RankCircuits.Cash.Proof.leaf ⟨65536, 0, 999994⟩ q66
                            have q513 := @RankCircuits.Cash.Proof.aj ℝ q3 q510 (RankCircuits.Cash.Proof.node q511 q512)
                            have q514 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q506 q509 q513
                            let q516 := e.eps
                            let q517 := RankCircuits.Cash.Proof.pre q516 1 RankCircuits.Cash.Proof.eps
                            let q518 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q517)) 1 RankCircuits.Cash.Proof.eps
                            let q519 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 1000000 RankCircuits.Cash.Proof.eps)
                            let q520 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q519) 1 RankCircuits.Cash.Proof.eps
                            have q521 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q519
                            have q522 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q516 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q516) q84
                              (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (And.right (eps_small e)))
                            have q523 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q39)
                            have q524 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q523 q82
                            have q525 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q524 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q39) q72
                            have q526 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q525 q287
                            have q527 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q526 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q39) q284
                            have q528 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q527 q281
                            have q529 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q528 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q39) q278
                            have q530 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q529 q162
                            have q531 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q530 q144
                            have q532 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q531 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q39) q274
                            have q533 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q532 q271
                            have q534 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q533 q268
                            have q535 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q534 q264
                            have q536 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q535 q260
                            have q537 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q536 q106
                            have q538 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q537 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q39) q250
                            have q539 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q538 q421
                            have q540 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q539 q206
                            have q541 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q540 q417
                            have q542 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q541 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q39) q408
                            have q543 := RankCircuits.Cash.Proof.preB q39 _ _ _ 15625 15625 q28
                            have q544 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q543 rfl
                            have q545 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q542 q544
                            have q546 := RankCircuits.Cash.Proof.preB q39 _ _ _ 31250 31250 q28
                            have q547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q546 rfl
                            have q548 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q545 q547
                            have q549 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q548 q41
                            have q550 := RankCircuits.Cash.Proof.preB q39 _ _ _ 125000 125000 q28
                            have q551 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q550 rfl
                            have q552 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q549 q551
                            have q553 := RankCircuits.Cash.Proof.preB q39 _ _ _ 250000 250000 q28
                            have q554 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q553 rfl
                            have q555 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q552 q554
                            have q556 := RankCircuits.Cash.Proof.preB q39 _ _ _ 500000 500000 q28
                            have q557 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q556 rfl
                            have q558 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q555 q557
                            have q559 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q517 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q560 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q516) q559
                            have q561 := @RankCircuits.Cash.Proof.aj ℝ q3 q519 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q517)
                            have q562 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q558 q560 q561
                            have q563 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q562 (And.left (eps_small e))
                            have q564 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q517)
                            have q565 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q517 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q566 := @RankCircuits.Cash.Proof.left1 ℝ _ q519 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q517) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q517) RankCircuits.Cash.Proof.z q519 q565
                              (@RankCircuits.Cash.Proof.azr ℝ q3 q519)
                            have q567 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q518 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            let q568 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q520
                            have q569 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q567 (@RankCircuits.Cash.Proof.azl ℝ q3 q568)
                            have q570 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q518 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q571 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q520 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q572 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q570 q571 q83
                            have q574 := fun (q515 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q518) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q520)) 1) =>
                              RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q521 q564 q566 q569 _ 1 5 2 (@RankCircuits.Cash.L.topD ℝ q3 q519) (RankCircuits.Cash.L.packD _ _ q522) (RankCircuits.Cash.L.packD _ _ q563)
                              (RankCircuits.Cash.L.negD _ _ _ q572 q515) (@Eq.refl Bool true)
                            have q575 := RankCircuits.Cash.L.negD _ _ _ q572 (RankCircuits.Cash.L.refute _ _ q574)
                            have q576 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q518) q568) RankCircuits.Cash.Proof.Kind.ge q575
                            have q577 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999994⟩) rfl
                            have q578 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999994⟩) (⟨0, 1, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q518) rfl
                            have q579 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999994⟩) (⟨1, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q520) rfl
                            have q580 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q578 q579 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q581 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q576 q577 q580
                            let q582 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999994⟩ q520
                            let q583 := RankCircuits.Cash.Proof.node q512 q582
                            have q584 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q512 q582) (@RankCircuits.Cash.Proof.aj ℝ q3 q511 q583)
                            let q585 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 999994⟩ q518
                            let q586 := RankCircuits.Cash.Proof.node q511 q583
                            have q587 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q584 (@RankCircuits.Cash.Proof.aj ℝ q3 q585 q586)
                            have q588 := @RankCircuits.Cash.Proof.aj ℝ q3 q510 (RankCircuits.Cash.Proof.node q585 q586)
                            have q589 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q587 q588
                            have q590 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q505 q514) q581 q589
                            have q591 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q516 _ _ _ 2 2 q28) rfl
                            let q592 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q516 2 RankCircuits.Cash.Proof.eps)
                            have q593 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q592
                            let q594 := RankCircuits.Cash.Proof.pre q516 4 RankCircuits.Cash.Proof.eps
                            let q595 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q594
                            have q596 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q595
                            let q597 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q592) 1 RankCircuits.Cash.Proof.eps
                            have q598 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q597 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q599 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q597 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            let q600 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q595) 1 RankCircuits.Cash.Proof.eps
                            let q601 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q600
                            have q602 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q599 (@RankCircuits.Cash.Proof.azl ℝ q3 q601)
                            have q603 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q593 q596 q591 q598 q602
                            have q604 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q600 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q605 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q599 q604 q83
                            have q606 := RankCircuits.Cash.L.negD _ _ 4 q605 (RankCircuits.Cash.L.packD _ _ q603)
                            have q607 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q597) (@Eq.refl Bool true)
                            have q608 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q600) rfl
                            let q609 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q597
                            let q610 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q600
                            have q611 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q607 q608 (@RankCircuits.Cash.Proof.aj ℝ q3 q609 q610)
                            have q612 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q442 q611 q606
                            have q613 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q609 q610) RankCircuits.Cash.Proof.Kind.eq q612
                            have q614 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1999989⟩) (⟨1, 0, 1999989⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q597) rfl
                            have q615 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 1999989⟩) (⟨0, 1, 3999979⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q600) rfl
                            let q616 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1999989⟩ q597
                            let q617 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3999979⟩ q600
                            have q618 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q614 q615 (@RankCircuits.Cash.Proof.aj ℝ q3 q616 q617)
                            let q619 := RankCircuits.Cash.Proof.node q512 q617
                            have q620 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q512 q617) (@RankCircuits.Cash.Proof.aj ℝ q3 q619 q582)
                            let q621 := RankCircuits.Cash.Proof.node q619 q582
                            have q622 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q620 (@RankCircuits.Cash.Proof.aj ℝ q3 q511 q621)
                            let q623 := RankCircuits.Cash.Proof.node q511 q621
                            have q624 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q622 (@RankCircuits.Cash.Proof.aj ℝ q3 q585 q623)
                            let q625 := RankCircuits.Cash.Proof.node q510 q616
                            have q626 := @RankCircuits.Cash.Proof.aj ℝ q3 q625 (RankCircuits.Cash.Proof.node q585 q623)
                            have q627 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q510 q616) q624 q626
                            have q628 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q590 (RankCircuits.Cash.Proof.heqMul _ _ _ q613 q618) q627
                            have q629 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q66 (⟨64, 0, 999994⟩) (⟨65536, 0, 999994⟩) (⟨13120, 0, 199998⟩) rfl
                            let q630 := RankCircuits.Cash.Proof.leaf ⟨13120, 0, 199998⟩ q66
                            have q631 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q629 (@RankCircuits.Cash.Proof.aj ℝ q3 q630 q617)
                            let q632 := RankCircuits.Cash.Proof.node q630 q617
                            have q633 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q631 (@RankCircuits.Cash.Proof.aj ℝ q3 q632 q582)
                            let q634 := RankCircuits.Cash.Proof.node q632 q582
                            have q635 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q633 (@RankCircuits.Cash.Proof.aj ℝ q3 q511 q634)
                            let q636 := RankCircuits.Cash.Proof.node q585 q439
                            let q637 := RankCircuits.Cash.Proof.node q511 q634
                            have q638 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q439 q585) q635 (@RankCircuits.Cash.Proof.aj ℝ q3 q636 q637)
                            let q639 := RankCircuits.Cash.Proof.node q485 q625
                            have q640 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q485 q625) (@RankCircuits.Cash.Proof.aj ℝ q3 q459 q639)
                            let q641 := RankCircuits.Cash.Proof.node q459 q639
                            have q642 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q640 (@RankCircuits.Cash.Proof.aj ℝ q3 q480 q641)
                            have q643 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q480 q641) (RankCircuits.Cash.Proof.node q636 q637)
                            have q644 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q642 q638 q643
                            have q645 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q491 q628 q644
                            have q646 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q336 (⟨0, 2048, 999994⟩) (⟨2048, 0, 999994⟩) rfl
                            have q647 := @RankCircuits.Cash.Proof.left1 ℝ _ q327 q343 q459 RankCircuits.Cash.Proof.z q327 q646 (@RankCircuits.Cash.Proof.azr ℝ q3 q327)
                            let q648 := RankCircuits.Cash.Proof.node q327 q382
                            have q649 := @RankCircuits.Cash.Proof.left0 ℝ _ q387 q382 q459 q327 q648 q647 (@RankCircuits.Cash.Proof.aj ℝ q3 q327 q382)
                            let q650 := RankCircuits.Cash.Proof.node q221 q240
                            have q651 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q649 (@RankCircuits.Cash.Proof.aj ℝ q3 q650 q648)
                            let q652 := RankCircuits.Cash.Proof.node q650 q648
                            have q653 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q651 (@RankCircuits.Cash.Proof.aj ℝ q3 q652 q639)
                            let q654 := RankCircuits.Cash.Proof.node q480 q326
                            have q655 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q326 q480) (@RankCircuits.Cash.Proof.aj ℝ q3 q654 q375)
                            have q656 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q654 q375) (RankCircuits.Cash.Proof.node q652 q639)
                            have q657 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q655 q653 q656
                            have q658 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q66 (⟨108236, 0, 199998⟩) (⟨13120, 0, 199998⟩) (⟨121356, 0, 199998⟩) rfl
                            let q659 := RankCircuits.Cash.Proof.leaf ⟨121356, 0, 199998⟩ q66
                            let q660 := RankCircuits.Cash.Proof.node q222 q617
                            have q661 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q658 (@RankCircuits.Cash.Proof.aj ℝ q3 q222 q617) (@RankCircuits.Cash.Proof.aj ℝ q3 q659 q660)
                            let q662 := RankCircuits.Cash.Proof.node q659 q660
                            have q663 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q661 (@RankCircuits.Cash.Proof.aj ℝ q3 q662 q582)
                            let q664 := RankCircuits.Cash.Proof.node q662 q582
                            have q665 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q663 (@RankCircuits.Cash.Proof.aj ℝ q3 q511 q664)
                            let q666 := RankCircuits.Cash.Proof.node q344 q241
                            have q667 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q636 q666) (RankCircuits.Cash.Proof.node q511 q664)
                            have q668 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q666 q636) q665 q667
                            have q669 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q657 q668 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q670 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q397 q645 q669
                            have q671 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q152 (⟨0, 16384, 999994⟩) (⟨16384, 0, 999994⟩) rfl
                            have q672 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q60 (⟨0, 262144, 999994⟩) (⟨262144, 0, 999994⟩) rfl
                            have q673 := @RankCircuits.Cash.Proof.left1 ℝ _ q55 q98 q480 RankCircuits.Cash.Proof.z q55 q672 (@RankCircuits.Cash.Proof.azr ℝ q3 q55)
                            have q674 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q114 (⟨0, 512, 999994⟩) (⟨512, 0, 999994⟩) rfl
                            have q675 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q55 q98) q121 q480 q326 q55 RankCircuits.Cash.Proof.z q55 q673 q674 (@RankCircuits.Cash.Proof.azr ℝ q3 q55)
                            have q676 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q675 q671 (@RankCircuits.Cash.Proof.azr ℝ q3 q55)
                            have q677 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q63 (⟨262144, 0, 999994⟩) (⟨0, 262142, 999994⟩) (⟨2, 0, 999994⟩) rfl
                            let q678 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 999994⟩ q63
                            have q679 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q677 (@RankCircuits.Cash.Proof.aj ℝ q3 q678 q376)
                            let q680 := RankCircuits.Cash.Proof.node q678 q376
                            have q681 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q679 (@RankCircuits.Cash.Proof.aj ℝ q3 q327 q680)
                            have q682 := @RankCircuits.Cash.Proof.aj ℝ q3 q650 (RankCircuits.Cash.Proof.node q327 q680)
                            have q683 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q681 q682
                            have q684 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q165 (⟨65536, 0, 999994⟩) (⟨0, 65536, 999994⟩) rfl
                            have q685 := @RankCircuits.Cash.Proof.right0 ℝ _ q510 q616 q174 RankCircuits.Cash.Proof.z q616 q684 (@RankCircuits.Cash.Proof.azl ℝ q3 q616)
                            have q686 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q111 (⟨1024, 0, 999994⟩) (⟨0, 1024, 999994⟩) rfl
                            have q687 := @RankCircuits.Cash.Proof.right0 ℝ _ q460 q481 q122 RankCircuits.Cash.Proof.z q481 q686 (@RankCircuits.Cash.Proof.azl ℝ q3 q481)
                            have q688 := @RankCircuits.Cash.Proof.right1 ℝ _ q438 q484 q122 q481 (RankCircuits.Cash.Proof.node q438 q481) q687 (@RankCircuits.Cash.Proof.aj ℝ q3 q438 q481)
                            have q689 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q438 q481) q616
                            have q690 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q688 q685 q689
                            have q691 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q683 q690 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q692 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q676 q691 (@RankCircuits.Cash.Proof.aj ℝ _ q55 _)
                            have q693 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q66 (⟨262144, 0, 999994⟩) (⟨121356, 0, 199998⟩) (⟨868924, 0, 999994⟩) rfl
                            let q694 := RankCircuits.Cash.Proof.leaf ⟨868924, 0, 999994⟩ q66
                            have q695 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1423664935211, 0, 71427642859⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q694
                            have q696 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q693 q695
                            let q697 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1423664935211, 0, 71427642859⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q694
                            have q698 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q696 (@RankCircuits.Cash.Proof.aj ℝ q3 q697 q660)
                            let q699 := RankCircuits.Cash.Proof.node q697 q660
                            have q700 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q698 (@RankCircuits.Cash.Proof.aj ℝ q3 q699 q582)
                            let q701 := RankCircuits.Cash.Proof.node q699 q582
                            have q702 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q700 (@RankCircuits.Cash.Proof.aj ℝ q3 q511 q701)
                            let q703 := RankCircuits.Cash.Proof.node q56 q241
                            have q704 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q56 q241) (@RankCircuits.Cash.Proof.aj ℝ q3 q344 q703)
                            let q705 := RankCircuits.Cash.Proof.node q344 q703
                            have q706 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q704 (@RankCircuits.Cash.Proof.aj ℝ q3 q636 q705)
                            have q707 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q636 q705) (RankCircuits.Cash.Proof.node q511 q701)
                            have q708 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q706 q702 q707
                            have q709 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q692 q708 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q710 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q204 q670 q709
                            have q711 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q516 _ _ _ 1 1 q28) rfl
                            have q712 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q518 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q713 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q518 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q714 := @RankCircuits.Cash.Proof.left1 ℝ _ q609 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q518) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q518) RankCircuits.Cash.Proof.z q609 q713
                              (@RankCircuits.Cash.Proof.azr ℝ q3 q609)
                            have q715 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q564 q593 q711 q712 q714
                            have q716 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q715)
                            have q717 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1999989⟩) (⟨0, 1, 1999989⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q597) rfl
                            have q718 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1999989⟩) (⟨1, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q518) rfl
                            let q719 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1999989⟩ q597
                            let q720 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 999994⟩ q518
                            have q721 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q717 q718 (@RankCircuits.Cash.Proof.aj ℝ q3 q719 q720)
                            have q722 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q270
                            have q723 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q356 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q724 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q356 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            let q725 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q270) 1 RankCircuits.Cash.Proof.eps
                            let q726 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q725
                            have q727 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q724 (@RankCircuits.Cash.Proof.azl ℝ q3 q726)
                            have q728 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q358 q722 q271 q723 q727
                            have q729 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q725 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q730 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q724 q729 q83
                            have q731 := RankCircuits.Cash.L.negD _ _ 4 q730 (RankCircuits.Cash.L.packD _ _ q728)
                            have q732 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q356) rfl
                            have q733 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q725) rfl
                            have q734 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q732 q733 (@RankCircuits.Cash.Proof.aj ℝ _ q360 _)
                            have q735 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q442 q734 q731
                            have q736 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q360 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q725)) RankCircuits.Cash.Proof.Kind.eq q735
                            have q737 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16384, 0, 999994⟩) (⟨16384, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q356) rfl
                            have q738 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16384, 0, 999994⟩) (⟨0, 8192, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q725) rfl
                            have q739 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q737 q738 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q740 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q716 q721) (RankCircuits.Cash.Proof.heqMul _ _ _ q736 q739) (@RankCircuits.Cash.Proof.both ℝ _ q719 q720 _ _ _ _ _
                              (@RankCircuits.Cash.Proof.ajs ℝ _ q719 _) (@RankCircuits.Cash.Proof.aj ℝ _ q720 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            have q741 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q214 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q742 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q214 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q743 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q214) q409 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q214) RankCircuits.Cash.Proof.z q409 q742
                              (@RankCircuits.Cash.Proof.azl ℝ q3 q409)
                            have q744 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q210 q405 q417 q741 q743
                            have q745 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q403 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q746 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q742 q745 q83
                            have q747 := RankCircuits.Cash.L.negD _ _ 4 q746 (RankCircuits.Cash.L.packD _ _ q744)
                            have q748 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q214) rfl
                            have q749 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q403) rfl
                            let q750 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q403
                            have q751 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q748 q749 (@RankCircuits.Cash.Proof.aj ℝ q3 q215 q750)
                            have q752 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q442 q751 q747
                            have q753 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q215 q750) RankCircuits.Cash.Proof.Kind.eq q752
                            have q754 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 999994⟩) (⟨128, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q214) rfl
                            have q755 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨128, 0, 999994⟩) (⟨0, 64, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q403) rfl
                            let q756 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 999994⟩ q214
                            let q757 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 999994⟩ q403
                            have q758 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q754 q755 (@RankCircuits.Cash.Proof.aj ℝ q3 q756 q757)
                            have q759 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q740 (RankCircuits.Cash.Proof.heqMul _ _ _ q753 q758) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q756 q757 _ _ _
                              (@RankCircuits.Cash.Proof.left0 ℝ _ _ q719 q756 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q756) (@RankCircuits.Cash.Proof.aj ℝ _ _ q719)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q757)
                              (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            have q760 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q725 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q761 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q725 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q762 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q333)
                            have q763 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q761 q762
                            have q764 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q722 q331 q268 q760 q763
                            have q765 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q333 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q766 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q725) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q333) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q725)
                              (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q333) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q761 q765 q83
                            have q767 := RankCircuits.Cash.L.negD _ _ 4 q766 (RankCircuits.Cash.L.packD _ _ q764)
                            have q768 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q725) rfl
                            have q769 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q333) rfl
                            let q770 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q333
                            have q771 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q768 q769 (@RankCircuits.Cash.Proof.aj ℝ q3 q726 q770)
                            have q772 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q442 q771 q767
                            have q773 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q726 q770) RankCircuits.Cash.Proof.Kind.eq q772
                            have q774 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8192, 0, 999994⟩) (⟨8192, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q725) rfl
                            have q775 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8192, 0, 999994⟩) (⟨0, 4096, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q333) rfl
                            let q776 := RankCircuits.Cash.Proof.leaf ⟨8192, 0, 999994⟩ q725
                            let q777 := RankCircuits.Cash.Proof.leaf ⟨0, 4096, 999994⟩ q333
                            have q778 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q774 q775 (@RankCircuits.Cash.Proof.aj ℝ q3 q776 q777)
                            let q780 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 5 RankCircuits.Cash.Proof.eps)
                            let q781 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q780) 1 RankCircuits.Cash.Proof.eps
                            let q782 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q781
                            let q783 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 4 RankCircuits.Cash.Proof.eps)
                            let q784 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q783) 1 RankCircuits.Cash.Proof.eps
                            let q785 := RankCircuits.Cash.Proof.node q782 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q784) q67)
                            have q786 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q783
                            have q787 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q780
                            have q788 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 4 1 q28) rfl
                            let q789 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q784
                            have q790 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q784 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q791 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q790 q75 q83
                            have q792 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q791 (@RankCircuits.Cash.Proof.azr ℝ q3 q782)
                            have q793 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q786 q70 q787 q788 (@RankCircuits.Cash.Proof.aj ℝ q3 q789 q74) q792
                            have q796 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 2 2 q28) rfl
                            have q798 := fun (q795 : RankCircuits.Cash.L.D q783 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q796 _ _ _ (RankCircuits.Cash.L.refute _ _ q89) (RankCircuits.Cash.L.refute _ _ q89) q795 rfl
                            have q800 := fun (q794 : RankCircuits.Cash.L.D q780 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q788 _ 1 _ (RankCircuits.Cash.L.refute _ _ q798) (RankCircuits.Cash.L.packD _ _ q87) q794 rfl
                            have q801 := @RankCircuits.Cash.L.weaken ℝ _ q780 1 3 rfl (RankCircuits.Cash.L.refute _ _ q800)
                            have q803 := fun (q779 : RankCircuits.Cash.L.D q785 3) => RankCircuits.Cash.L.orClash _ _ _ _ q793 q801 q779
                            have q804 := @RankCircuits.Cash.L.unpackD ℝ q3 q785 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q803)
                            have q805 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999994⟩) (⟨1, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q781) (@Eq.refl Bool true)
                            have q806 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999994⟩) (⟨0, 1, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q784) rfl
                            have q807 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999994⟩) (⟨0, 1, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q66) rfl
                            have q808 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q806 q807 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            let q809 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 999994⟩ q784
                            let q810 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 999994⟩ q66
                            have q811 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999994⟩ q781) (RankCircuits.Cash.Proof.node q809 q810)
                            have q812 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q805 q808 q811
                            let q813 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 250000 RankCircuits.Cash.Proof.eps)
                            have q814 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q813
                            let q815 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 500000 RankCircuits.Cash.Proof.eps)
                            have q816 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q815
                            let q817 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q813) 1 RankCircuits.Cash.Proof.eps
                            have q818 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q817 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q819 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q817 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            let q820 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q815) 1 RankCircuits.Cash.Proof.eps
                            let q821 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q820
                            have q822 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q819 (@RankCircuits.Cash.Proof.azr ℝ q3 q821)
                            have q823 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q814 q816 q554 q818 q822
                            have q824 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q823)
                            have q825 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 999994⟩) (⟨0, 2, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q820) (@Eq.refl Bool true)
                            have q826 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 999994⟩) (⟨4, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q817) (@Eq.refl Bool true)
                            let q827 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 999994⟩ q820
                            let q828 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 999994⟩ q817
                            have q829 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q825 q826 (@RankCircuits.Cash.Proof.aj ℝ q3 q827 q828)
                            have q830 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q804 q812) (RankCircuits.Cash.Proof.heqMul _ _ _ q824 q829) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q827 q828 _ _ _
                              (@RankCircuits.Cash.Proof.aj ℝ _ _ q827) (@RankCircuits.Cash.Proof.left0 ℝ _ q809 q810 q828 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q809 q828) (@RankCircuits.Cash.Proof.aj ℝ _ _ q810))
                              (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            have q831 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q773 q778) q830 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                              (@RankCircuits.Cash.Proof.left1 ℝ _ q776 q777 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q777 _) (@RankCircuits.Cash.Proof.aj ℝ _ q776 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            have q832 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 31250 RankCircuits.Cash.Proof.eps))
                            let q833 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q39 31250 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                            have q834 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q833 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q835 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q833 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q836 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q45)
                            have q837 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q835 q836
                            have q838 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q832 q42 q547 q834 q837
                            have q839 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q838)
                            have q840 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 999994⟩) (⟨0, 16, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q45) rfl
                            have q841 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16, 999994⟩) (⟨32, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q833) (@Eq.refl Bool true)
                            let q842 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 999994⟩ q45
                            let q843 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 999994⟩ q833
                            have q844 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q840 q841 (@RankCircuits.Cash.Proof.aj ℝ q3 q842 q843)
                            have q845 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q39 _ _ _ 5 5 q28) rfl
                            have q846 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q781 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q847 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q781 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q848 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q230)
                            have q849 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q847 q848
                            have q850 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q787 q226 q845 q846 q849
                            have q851 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q230 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q852 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q781) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q230) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q781)
                              (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q230) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q847 q851 q83
                            have q853 := RankCircuits.Cash.L.negD _ _ 4 q852 (RankCircuits.Cash.L.packD _ _ q850)
                            have q854 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q781) rfl
                            have q855 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q230) rfl
                            let q856 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q230
                            have q857 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q854 q855 (@RankCircuits.Cash.Proof.aj ℝ q3 q782 q856)
                            have q858 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q442 q857 q853
                            have q859 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q782 q856) RankCircuits.Cash.Proof.Kind.eq q858
                            have q860 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 999994⟩) (⟨0, 1, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q781) rfl
                            have q861 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 999994⟩) (⟨1, 0, 1999989⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q230) rfl
                            let q862 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1999989⟩ q230
                            have q863 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999994⟩ q781) q862
                            have q864 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q860 q861 q863
                            have q865 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q839 q844) (RankCircuits.Cash.Proof.heqMul _ _ _ q859 q864) (@RankCircuits.Cash.Proof.left0 ℝ _ q842 q843 _ _ _
                              (@RankCircuits.Cash.Proof.right1 ℝ _ _ q862 q842 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q842 q862) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q843))
                            have q866 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q781 (⟨1, 0, 999994⟩) (⟨0, 1, 999994⟩) rfl
                            have q867 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999994⟩ q781) q827 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999994⟩ q781) RankCircuits.Cash.Proof.z q827 q866
                              (@RankCircuits.Cash.Proof.azl ℝ q3 q827)
                            have q868 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q867 (@RankCircuits.Cash.Proof.aj ℝ q3 q777 q827)
                            let q869 := RankCircuits.Cash.Proof.node q777 q827
                            let q870 := RankCircuits.Cash.Proof.node q842 q862
                            have q871 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q868 (@RankCircuits.Cash.Proof.aj ℝ q3 q869 q870)
                            let q872 := RankCircuits.Cash.Proof.node q869 q870
                            have q873 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q871 (@RankCircuits.Cash.Proof.aj ℝ q3 q776 q872)
                            let q874 := RankCircuits.Cash.Proof.node q828 q843
                            have q875 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q828 q843) (@RankCircuits.Cash.Proof.aj ℝ q3 q874 q809)
                            let q876 := RankCircuits.Cash.Proof.node q874 q809
                            have q877 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q875 (@RankCircuits.Cash.Proof.aj ℝ q3 q876 q810)
                            let q878 := RankCircuits.Cash.Proof.node q876 q810
                            have q879 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q776 q872) q878
                            have q880 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q873 q877 q879
                            have q881 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q831 q865 q880
                            have q882 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q725 (⟨0, 8192, 999994⟩) (⟨8192, 0, 999994⟩) rfl
                            have q883 := @RankCircuits.Cash.Proof.left1 ℝ _ q720 (RankCircuits.Cash.Proof.leaf ⟨0, 8192, 999994⟩ q725) q776 RankCircuits.Cash.Proof.z q720 q882 (@RankCircuits.Cash.Proof.azr ℝ q3 q720)
                            have q884 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q883 (@RankCircuits.Cash.Proof.aj ℝ q3 q720 q757)
                            let q885 := RankCircuits.Cash.Proof.node q720 q757
                            have q886 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q884 (@RankCircuits.Cash.Proof.aj ℝ q3 q885 q872)
                            let q887 := RankCircuits.Cash.Proof.node q885 q872
                            have q888 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q886 (@RankCircuits.Cash.Proof.aj ℝ q3 q887 q878)
                            let q889 := RankCircuits.Cash.Proof.leaf ⟨16384, 0, 999994⟩ q356
                            have q890 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q756 q889) q719) (RankCircuits.Cash.Proof.node q887 q878)
                            have q891 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q888 q890
                            have q892 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q759 q881 q891
                            have q893 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q48 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q894 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q48 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q895 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q817)
                            have q896 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q894 q895
                            have q897 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q44 q814 q551 q893 q896
                            have q898 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q817 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q899 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q48) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q817) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q48) (RankCircuits.Cash.Proof.leaf
                              ⟨0, 1, 0⟩ q817) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q894 q898 q83
                            have q900 := RankCircuits.Cash.L.negD _ _ 4 q899 (RankCircuits.Cash.L.packD _ _ q897)
                            have q901 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q48) rfl
                            have q902 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q817) rfl
                            let q903 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q817
                            have q904 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q901 q902 (@RankCircuits.Cash.Proof.aj ℝ q3 q49 q903)
                            have q905 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q442 q904 q900
                            have q906 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q49 q903) RankCircuits.Cash.Proof.Kind.eq q905
                            have q907 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 999994⟩) (⟨8, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q48) rfl
                            have q908 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 999994⟩) (⟨0, 4, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q817) rfl
                            let q909 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 999994⟩ q48
                            let q910 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 999994⟩ q817
                            have q911 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q907 q908 (@RankCircuits.Cash.Proof.aj ℝ q3 q909 q910)
                            let q913 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q283) 1 RankCircuits.Cash.Proof.eps
                            let q914 := RankCircuits.Cash.Proof.node q466 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q913) q74)
                            have q915 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q283
                            have q916 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q465 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            let q917 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q913
                            have q918 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q75 (@RankCircuits.Cash.Proof.azr ℝ q3 q917)
                            have q919 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q916 q918 (@RankCircuits.Cash.Proof.azl ℝ q3 q917)
                            have q920 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q462 q70 q915 q284 (@RankCircuits.Cash.Proof.aj ℝ q3 q466 q74) q919
                            have q921 := @RankCircuits.Cash.L.weaken ℝ _ q283 1 3 rfl (RankCircuits.Cash.L.refute _ _ q291)
                            have q922 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q913 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q923 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q922 q315 q83
                            have q924 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q469 q923 q83
                            have q926 := fun (q912 : RankCircuits.Cash.L.D q914 3) => RankCircuits.Cash.L.orClash _ _ _ _ q920 q921 (RankCircuits.Cash.L.negD _ _ _ q924 q912)
                            have q927 := @RankCircuits.Cash.L.unpackD ℝ q3 q914 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q926)
                            have q928 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨131072, 0, 999994⟩) (⟨131072, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q465) rfl
                            have q929 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨131072, 0, 999994⟩) (⟨0, 131072, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q913) rfl
                            have q930 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨131072, 0, 999994⟩) (⟨131072, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q66) rfl
                            have q931 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q929 q930 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            let q932 := RankCircuits.Cash.Proof.leaf ⟨131072, 0, 999994⟩ q465
                            let q933 := RankCircuits.Cash.Proof.leaf ⟨131072, 0, 999994⟩ q66
                            have q934 := @RankCircuits.Cash.Proof.aj ℝ q3 q932 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 131072, 999994⟩ q913) q933)
                            have q935 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q928 q931 q934
                            have q936 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q400 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q937 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q400 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q938 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q833)
                            have q939 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q937 q938
                            have q940 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q406 q832 q544 q936 q939
                            have q941 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q833 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q942 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q400) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q833) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q400)
                              (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q833) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q937 q941 q83
                            have q943 := RankCircuits.Cash.L.negD _ _ 4 q942 (RankCircuits.Cash.L.packD _ _ q940)
                            have q944 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q400) rfl
                            have q945 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q833) rfl
                            let q946 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q833
                            have q947 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q944 q945 (@RankCircuits.Cash.Proof.aj ℝ q3 q401 q946)
                            have q948 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q442 q947 q943
                            have q949 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q401 q946) RankCircuits.Cash.Proof.Kind.eq q948
                            have q950 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 999994⟩) (⟨64, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q400) rfl
                            have q951 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨64, 0, 999994⟩) (⟨0, 32, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q833) rfl
                            let q952 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 999994⟩ q400
                            let q953 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 999994⟩ q833
                            have q954 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q950 q951 (@RankCircuits.Cash.Proof.aj ℝ q3 q952 q953)
                            have q955 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q913 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q956 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q913 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q957 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q913) q497 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q913) RankCircuits.Cash.Proof.z q497 q956
                              (@RankCircuits.Cash.Proof.azl ℝ q3 q497)
                            have q958 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q915 q496 q281 q955 q957
                            have q959 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q494 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q960 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q956 q959 q83
                            have q961 := RankCircuits.Cash.L.negD _ _ 4 q960 (RankCircuits.Cash.L.packD _ _ q958)
                            have q962 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q913) rfl
                            have q963 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q494) rfl
                            have q964 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q962 q963 (@RankCircuits.Cash.Proof.aj ℝ _ q917 _)
                            have q965 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q442 q964 q961
                            have q966 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q917 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q494)) RankCircuits.Cash.Proof.Kind.eq q965
                            have q967 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨131072, 0, 999994⟩) (⟨131072, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q913) rfl
                            have q968 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨131072, 0, 999994⟩) (⟨0, 65536, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q494) rfl
                            have q969 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q967 q968 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q970 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q949 q954) (RankCircuits.Cash.Proof.heqMul _ _ _ q966 q969) (@RankCircuits.Cash.Proof.left1 ℝ _ q952 q953 _ _ _
                              (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q953 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q953 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q952 _))
                            have q971 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q913 (⟨0, 131072, 999994⟩) (⟨131072, 0, 999994⟩) rfl
                            let q972 := RankCircuits.Cash.Proof.leaf ⟨0, 65536, 999994⟩ q494
                            let q973 := RankCircuits.Cash.Proof.node q953 q972
                            have q974 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q971 (@RankCircuits.Cash.Proof.azl ℝ q3 q973)
                            have q975 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q974 (@RankCircuits.Cash.Proof.aj ℝ q3 q973 q933)
                            let q976 := RankCircuits.Cash.Proof.node q952 q932
                            have q977 := @RankCircuits.Cash.Proof.aj ℝ q3 q976 (RankCircuits.Cash.Proof.node q973 q933)
                            have q978 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q932 q952) q975 q977
                            have q979 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q927 q935) q970 q978
                            have q980 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q906 q911) q979 (@RankCircuits.Cash.Proof.both ℝ _ q909 q910 q976 _ _ _ _
                              (@RankCircuits.Cash.Proof.aj ℝ _ q909 q976) (@RankCircuits.Cash.Proof.right0 ℝ _ q973 q933 q910 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q910 q973) (@RankCircuits.Cash.Proof.aj ℝ _ _ q933))
                              (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            have q981 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q63 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q982 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q63 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q983 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q63) q789 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q63) RankCircuits.Cash.Proof.z q789 q982
                              (@RankCircuits.Cash.Proof.azl ℝ q3 q789)
                            have q984 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q69 q786 q796 q981 q983
                            have q985 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q784 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q986 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q982 q985 q83
                            have q987 := RankCircuits.Cash.L.negD _ _ 4 q986 (RankCircuits.Cash.L.packD _ _ q984)
                            have q988 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q63) rfl
                            have q989 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q784) rfl
                            have q990 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q988 q989 (@RankCircuits.Cash.Proof.aj ℝ _ q73 _)
                            have q991 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q442 q990 q987
                            have q992 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q73 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q784)) RankCircuits.Cash.Proof.Kind.eq q991
                            have q993 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 999994⟩) (⟨0, 2, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q63) rfl
                            have q994 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 999994⟩) (⟨1, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q784) rfl
                            have q995 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q993 q994 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q996 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q980 (RankCircuits.Cash.Proof.heqMul _ _ _ q992 q995) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                              (@RankCircuits.Cash.Proof.left1 ℝ _ q909 q976 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q976 _) (@RankCircuits.Cash.Proof.aj ℝ _ q909 _)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q933 _ _ _
                              (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q933)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            let q998 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q594
                            let q999 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q998) 1 RankCircuits.Cash.Proof.eps
                            have q1000 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q998
                            have q1001 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 7⟩) rfl
                            have q1002 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q594) rfl
                            have q1003 := RankCircuits.Cash.L.posScaleD _ _ _ _ q1001 q1002 (@RankCircuits.Cash.L.topD ℝ q3 q595)
                            have q1007 := fun (q1005 : RankCircuits.Cash.L.D q225 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q845 _ _ _ (RankCircuits.Cash.L.refute _ _ q800) (RankCircuits.Cash.L.refute _ _ q800) q1005 rfl
                            have q1009 := fun (q1004 : RankCircuits.Cash.L.D q228 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q224 _ _ _ (RankCircuits.Cash.L.refute _ _ q1007) (RankCircuits.Cash.L.refute _ _ q1007) q1004 rfl
                            have q1010 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl
                            have q1011 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q516 1 _ q592 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q516 _
                              (@RankCircuits.Cash.Proof.normAtom ℝ q3 q516)) q711) q591
                            have q1012 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) q28 rfl
                            have q1013 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 8) q1012
                            have q1014 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q1011 q1013 q1002
                            have q1015 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 (h e) 8) q1014
                            have q1016 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q524 q796
                            have q1017 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1016 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q39) q788
                            have q1018 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1017 q845
                            have q1019 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1018 q224
                            have q1020 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q227 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q1021 := RankCircuits.Cash.Proof.normNeg _ _ _ q1019 q1020
                            have q1022 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1015 q1021 (@RankCircuits.Cash.Proof.aj ℝ _ q998 _)
                            have q1024 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q594) rfl
                            have q1025 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q227) rfl
                            have q1026 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1024 q1025 (@RankCircuits.Cash.Proof.aj ℝ _ q595 _)
                            have q1028 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q227) rfl
                            have q1029 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1002 q1028 (@RankCircuits.Cash.Proof.aj ℝ _ q998 _)
                            have q1031 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q227 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q1032 := @RankCircuits.Cash.Proof.left1 ℝ _ q998 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q227) q228 RankCircuits.Cash.Proof.z q998 q1031 (@RankCircuits.Cash.Proof.azr ℝ q3 q998)
                            have q1033 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q233 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            let q1034 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q999
                            have q1035 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1033 (@RankCircuits.Cash.Proof.azl ℝ q3 q1034)
                            have q1036 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q233 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q1037 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q999 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q1038 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1036 q1037 q83
                            have q1043 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 3999979⟩) rfl
                            have q1044 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3999979⟩) (⟨0, 1, 3999979⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q233) rfl
                            have q1045 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3999979⟩) (⟨1, 0, 3999979⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q999) rfl
                            have q1046 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1044 q1045 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q1049 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                            have q1050 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q28 rfl
                            have q1051 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                            have q1052 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
                            have q1053 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q28 rfl
                            have q1054 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                            have q1055 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q28 rfl
                            have q1056 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q1057 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q5 q5 q7 q7 q1055 q1056
                            have q1058 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q1057 q5 q1052 q7 q1053 q1054
                            have q1059 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q1058 q1058 q1010 q1010 q1050 q1051
                            have q1060 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨64, 0, 0⟩) rfl
                            have q1061 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨15625, 0, 0⟩) (⟨64, 0, 0⟩) (⟨1000000, 0, 0⟩) q28 rfl
                            have q1062 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q6 q1059 q8 q1060 q1061 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q1063 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999⟩) rfl
                            have q1064 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1000000, 0, 0⟩) rfl
                            have q1065 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                            have q1066 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                            have q1067 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q1068 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1067 q1066 q83
                            have q1069 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q1049 q1062 q1063 q1064 q1065 q1068
                            have q1070 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                            have q1071 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q65 (RankCircuits.Cash.Proof.leaf
                              ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q65 q1070 (@RankCircuits.Cash.Proof.azl ℝ q3 q65)
                            have q1072 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q28 rfl
                            have q1073 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                            have q1074 := RankCircuits.Cash.L.posScaleD _ _ _ _ q1063 q1072 q1073
                            have q1075 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                            have q1076 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q28 rfl
                            have q1077 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 1000000) q1076
                            have q1078 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q1077 q1072
                            have q1079 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 1 1000000) q1078
                            have q1080 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q1081 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q39) q1080
                            have q1082 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64)
                            have q1083 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1079 q1081 q1082
                            have q1084 := And.left (And.right (And.right (And.right (eps_small e))))
                            have q1085 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1083 q1084
                            have q1086 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q64) rfl
                            have q1087 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1065 q1086 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q1088 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q1064 q1087 (RankCircuits.Cash.L.packD _ _ q1085)
                            have q1089 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q64 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                            have q1090 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q136 q1089 q83
                            have q1091 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q28 rfl
                            have q1092 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q64) rfl
                            have q1093 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q65
                            have q1094 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1091 q1092 q1093
                            have q1095 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q1063 q1094 (RankCircuits.Cash.L.negD _ _ _ q1090 q1088)
                            have q1096 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q1097 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                            have q1098 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1097 (@RankCircuits.Cash.Proof.azl ℝ q3 q74)
                            have q1099 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1096 q1098 (@RankCircuits.Cash.Proof.azl ℝ q3 q74)
                            have q1101 := fun (q1048 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                              (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q74)) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q70 q1069 q1071 q1099 1 _ _ _
                              (RankCircuits.Cash.L.packD _ _ q87) q1074 q1095 q1048 (@Eq.refl Bool true)
                            have q1102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1096 (@RankCircuits.Cash.Proof.both ℝ _ _ q74 _ q67 _ _ _ q1097 q315 q83) q83
                            have q1103 := RankCircuits.Cash.L.negD _ _ _ q1102 (RankCircuits.Cash.L.refute _ _ q1101)
                            have q1104 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                              (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q67)) RankCircuits.Cash.Proof.Kind.ge q1103
                            have q1106 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q246 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q1107 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q246 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q1108 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q211)
                            have q1109 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1107 q1108
                            have q1110 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q248 q208 q421 q1106 q1109
                            have q1111 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q211 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q1112 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q246) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q211) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q246)
                              (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q211) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1107 q1111 q83
                            have q1113 := RankCircuits.Cash.L.negD _ _ 4 q1112 (RankCircuits.Cash.L.packD _ _ q1110)
                            have q1114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q246) rfl
                            have q1115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q211) rfl
                            let q1116 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q211
                            have q1117 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1114 q1115 (@RankCircuits.Cash.Proof.aj ℝ q3 q252 q1116)
                            have q1118 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q442 q1117 q1113
                            have q1119 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q252 q1116) RankCircuits.Cash.Proof.Kind.eq q1118
                            have q1120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 999994⟩) (⟨512, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q246) rfl
                            have q1121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨512, 0, 999994⟩) (⟨0, 256, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q211) rfl
                            let q1122 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 999994⟩ q246
                            let q1123 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 999994⟩ q211
                            have q1124 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1120 q1121 (@RankCircuits.Cash.Proof.aj ℝ q3 q1122 q1123)
                            let q1126 := RankCircuits.Cash.Proof.node q1034 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q600))
                            have q1127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                            have q1128 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                            have q1129 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q1049 q1058 q1001 q1010 q1127 q1128
                            have q1130 := @RankCircuits.Cash.Proof.ajs ℝ q3 q601 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            have q1131 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                            have q1132 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q600 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have q1133 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1131 q1132 q83
                            have q1134 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1133 (@RankCircuits.Cash.Proof.azr ℝ q3 q1034)
                            have q1135 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q596 q1129 q1000 q1002 q1130 q1134
                            have q1139 := fun (q1137 : RankCircuits.Cash.L.D q592 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q711 1 1 _ (RankCircuits.Cash.L.packD _ _ q522) (RankCircuits.Cash.L.packD _ _ q522) q1137 rfl
                            have q1141 := fun (q1136 : RankCircuits.Cash.L.D q595 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q591 _ _ _ (RankCircuits.Cash.L.refute _ _ q1139) (RankCircuits.Cash.L.refute _ _ q1139) q1136 rfl
                            have q1142 := @RankCircuits.Cash.L.weaken ℝ _ q595 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1141)
                            have q1143 := RankCircuits.Cash.L.posScaleD _ _ _ _ q1001 q1002 q1142
                            have q1145 := fun (q1125 : RankCircuits.Cash.L.D q1126 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1135 q1143 q1125
                            have q1146 := @RankCircuits.Cash.L.unpackD ℝ q3 q1126 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1145)
                            have q1147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3999979⟩) (⟨0, 1, 3999979⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q999) rfl
                            have q1148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨0, 1, 3999979⟩) (⟨0, 3, 3999979⟩) q16 rfl
                            have q1149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3999979⟩) (⟨1, 0, 3999979⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q600) rfl
                            have q1150 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1148 q1149 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            let q1151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3999979⟩ q600
                            have q1152 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3999979⟩ q999) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3, 3999979⟩ (RankCircuits.Cash.Proof.pre
                              (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1151)
                            have q1153 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1147 q1150 q1152
                            have q1154 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1119 q1124) (RankCircuits.Cash.Proof.heqMul _ _ _ q1146 q1153) (@RankCircuits.Cash.Proof.both ℝ _ q1122 q1123 _ _ _ _ _
                              (@RankCircuits.Cash.Proof.aj ℝ _ q1122 _) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q1151 q1123 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1123 q1151) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                              (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                            have q1155 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q999 (⟨1, 0, 3999979⟩) (⟨0, 1, 3999979⟩) rfl
                            let q1156 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3999979⟩ q233
                            let q1157 := RankCircuits.Cash.Proof.node q1156 q1122
                            have q1158 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q1156 q1122) q1155 (@RankCircuits.Cash.Proof.azr ℝ q3 q1157)
                            have q1159 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1157
                            have q1160 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1158 q1159
                            have q1161 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨0, 6, 0⟩) (⟨0, 3, 3999979⟩) (⟨0, 23999883, 3999979⟩) rfl
                            have q1162 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1161 (@RankCircuits.Cash.Proof.aj ℝ _ _ q67)
                            let q1163 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 23999883, 3999979⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q67
                            let q1164 := RankCircuits.Cash.Proof.node q1123 q1151
                            have q1165 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1162 (@RankCircuits.Cash.Proof.aj ℝ q3 q1163 q1164)
                            have q1166 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1157) (RankCircuits.Cash.Proof.node q1163 q1164)
                            have q1167 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1160 q1165 q1166
                            have q1169 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q820 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q1170 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q820 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                            have q1171 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q820) q568 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q820) RankCircuits.Cash.Proof.z q568 q1170
                              (@RankCircuits.Cash.Proof.azl ℝ q3 q568)
                            have q1172 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q816 q521 q557 q1169 q1171
                            have q1173 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q520 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have q1174 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1170 q1173 q83
                            have q1175 := RankCircuits.Cash.L.negD _ _ 4 q1174 (RankCircuits.Cash.L.packD _ _ q1172)
                            have q1176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q820) rfl
                            have q1177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q520) rfl
                            let q1178 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q520
                            have q1179 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1176 q1177 (@RankCircuits.Cash.Proof.aj ℝ q3 q821 q1178)
                            have q1180 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q442 q1179 q1175
                            have q1181 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q821 q1178) RankCircuits.Cash.Proof.Kind.eq q1180
                            have q1182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 999994⟩) (⟨2, 0, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q820) rfl
                            have q1183 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 999994⟩) (⟨0, 1, 999994⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q520) rfl
                            let q1184 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 999994⟩ q820
                            let q1185 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 999994⟩ q520
                            have q1186 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1182 q1183 (@RankCircuits.Cash.Proof.aj ℝ q3 q1184 q1185)
                            have q1188 := @RankCircuits.Cash.Proof.aj ℝ q3 q909 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            let q1189 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 999994⟩ q63
                            let q1190 := RankCircuits.Cash.Proof.node q1122 q1189
                            have q1191 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q1189 q1122) (@RankCircuits.Cash.Proof.aj ℝ q3 q1156 q1190)
                            let q1192 := RankCircuits.Cash.Proof.node q1156 q1190
                            have q1193 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1191 (@RankCircuits.Cash.Proof.aj ℝ q3 q1192 q976)
                            let q1194 := RankCircuits.Cash.Proof.node q909 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            have q1195 := @RankCircuits.Cash.Proof.aj ℝ q3 q1194 (RankCircuits.Cash.Proof.node q1192 q976)
                            have q1196 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1188 q1193 q1195
                            have q1197 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q66 (⟨131072, 0, 999994⟩) (⟨0, 1, 0⟩) (⟨0, 868923, 999994⟩) rfl
                            let q1198 := RankCircuits.Cash.Proof.leaf ⟨0, 868923, 999994⟩ q66
                            have q1199 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 23999883, 3999979⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1198
                            have q1200 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1197 q1199
                            let q1201 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 23999883, 3999979⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1198
                            have q1202 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1200 (@RankCircuits.Cash.Proof.aj ℝ q3 q1201 q1164)
                            let q1203 := RankCircuits.Cash.Proof.node q1201 q1164
                            have q1204 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1202 (@RankCircuits.Cash.Proof.aj ℝ q3 q1203 q1185)
                            let q1205 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q910 q973) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999994⟩ q784)
                            let q1206 := RankCircuits.Cash.Proof.node q1203 q1185
                            have q1207 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1204 (@RankCircuits.Cash.Proof.aj ℝ q3 q1205 q1206)
                            have q1208 := @RankCircuits.Cash.Proof.aj ℝ q3 q1184 (RankCircuits.Cash.Proof.node q1205 q1206)
                            have q1209 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1207 q1208
                            have q1210 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1196 q1209 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            let q1212 := RankCircuits.Cash.Proof.node q1189 q889
                            have q1213 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q889 q1189) (@RankCircuits.Cash.Proof.aj ℝ q3 q1122 q1212)
                            let q1214 := RankCircuits.Cash.Proof.node q756 q1156
                            let q1215 := RankCircuits.Cash.Proof.node q1122 q1212
                            have q1216 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q756 q1156) q1213 (@RankCircuits.Cash.Proof.aj ℝ q3 q1214 q1215)
                            let q1217 := RankCircuits.Cash.Proof.node q1214 q1215
                            let q1218 := RankCircuits.Cash.Proof.node q976 q719
                            have q1219 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1216 (@RankCircuits.Cash.Proof.ajs ℝ q3 q719 q976) (@RankCircuits.Cash.Proof.aj ℝ q3 q1217 q1218)
                            have q1220 := @RankCircuits.Cash.Proof.aj ℝ q3 q1194 (RankCircuits.Cash.Proof.node q1217 q1218)
                            have q1221 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1219 q1220
                            have q1222 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q820 (⟨0, 2, 999994⟩) (⟨2, 0, 999994⟩) rfl
                            have q1223 := @RankCircuits.Cash.Proof.left1 ℝ _ q777 q827 q1184 RankCircuits.Cash.Proof.z q777 q1222 (@RankCircuits.Cash.Proof.azr ℝ q3 q777)
                            have q1224 := @RankCircuits.Cash.Proof.left0 ℝ _ q869 q870 q1184 q777 (RankCircuits.Cash.Proof.node q777 q870) q1223 (@RankCircuits.Cash.Proof.aj ℝ q3 q777 q870)
                            have q1225 := @RankCircuits.Cash.Proof.aj ℝ q3 q885 (RankCircuits.Cash.Proof.node q777 q870)
                            have q1226 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1224 q1225
                            have q1227 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q817 (⟨4, 0, 999994⟩) (⟨0, 4, 999994⟩) rfl
                            have q1228 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q833 (⟨32, 0, 999994⟩) (⟨0, 32, 999994⟩) rfl
                            have q1229 := @RankCircuits.Cash.Proof.right0 ℝ _ q953 q972 q843 RankCircuits.Cash.Proof.z q972 q1228 (@RankCircuits.Cash.Proof.azl ℝ q3 q972)
                            have q1230 := @RankCircuits.Cash.Proof.both ℝ _ q828 q843 q910 q973 RankCircuits.Cash.Proof.z q972 q972 q1227 q1229 (@RankCircuits.Cash.Proof.azl ℝ q3 q972)
                            have q1231 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q784 (⟨0, 1, 999994⟩) (⟨1, 0, 999994⟩) rfl
                            have q1232 := @RankCircuits.Cash.Proof.both ℝ _ q874 q809 (RankCircuits.Cash.Proof.node q910 q973) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999994⟩ q784) q972 RankCircuits.Cash.Proof.z q972 q1230 q1231
                              (@RankCircuits.Cash.Proof.azr ℝ q3 q972)
                            have q1233 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q66 (⟨0, 1, 999994⟩) (⟨0, 868923, 999994⟩) (⟨0, 868924, 999994⟩) rfl
                            let q1234 := RankCircuits.Cash.Proof.leaf ⟨0, 868924, 999994⟩ q66
                            have q1235 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 23999883, 3999979⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1234
                            have q1236 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1233 q1235
                            let q1237 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 23999883, 3999979⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1234
                            have q1238 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1236 (@RankCircuits.Cash.Proof.aj ℝ q3 q1237 q1164)
                            have q1239 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q1237 q1164) q1185
                            have q1240 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1238 q1239
                            have q1241 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1232 q1240 (@RankCircuits.Cash.Proof.aj ℝ _ q972 _)
                            have q1242 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1226 q1241 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q1243 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1221 q1242 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q1245 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q214 (⟨0, 128, 999994⟩) (⟨128, 0, 999994⟩) rfl
                            have q1246 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q233 (⟨1, 0, 3999979⟩) (⟨0, 1, 3999979⟩) rfl
                            have q1247 := @RankCircuits.Cash.Proof.both ℝ _ q221 q240 q756 q1156 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1245 q1246 q83
                            have q1248 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q246 (⟨0, 512, 999994⟩) (⟨512, 0, 999994⟩) rfl
                            have q1249 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q63 (⟨2, 0, 999994⟩) (⟨0, 2, 999994⟩) rfl
                            have q1250 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q356 (⟨0, 16384, 999994⟩) (⟨16384, 0, 999994⟩) rfl
                            have q1251 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1249 q1250 q83
                            have q1252 := @RankCircuits.Cash.Proof.both ℝ _ q327 q680 q1122 q1212 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1248 q1251 q83
                            have q1253 := @RankCircuits.Cash.Proof.both ℝ _ q650 (RankCircuits.Cash.Proof.node q327 q680) q1214 q1215 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1247 q1252 q83
                            have q1254 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q400 (⟨0, 64, 999994⟩) (⟨64, 0, 999994⟩) rfl
                            have q1255 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q465 (⟨0, 131072, 999994⟩) (⟨131072, 0, 999994⟩) rfl
                            have q1256 := @RankCircuits.Cash.Proof.both ℝ _ q438 q481 q952 q932 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1254 q1255 q83
                            have q1257 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q597 (⟨1, 0, 1999989⟩) (⟨0, 1, 1999989⟩) rfl
                            have q1258 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q438 q481) q616 q976 q719 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1256 q1257 q83
                            have q1259 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1253 q1258 q83
                            have q1260 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q48 (⟨0, 8, 999994⟩) (⟨8, 0, 999994⟩) rfl
                            have q1261 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            have q1262 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1260 q1261
                            have q1263 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            have q1264 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1262 q1259 q1263
                            have q1265 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q518 (⟨0, 1, 999994⟩) (⟨1, 0, 999994⟩) rfl
                            have q1266 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q403 (⟨64, 0, 999994⟩) (⟨0, 64, 999994⟩) rfl
                            have q1267 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1265 q1266 q83
                            have q1268 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q333 (⟨4096, 0, 999994⟩) (⟨0, 4096, 999994⟩) rfl
                            have q1269 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q45 (⟨16, 0, 999994⟩) (⟨0, 16, 999994⟩) rfl
                            have q1270 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q230 (⟨0, 1, 1999989⟩) (⟨1, 0, 1999989⟩) rfl
                            have q1271 := @RankCircuits.Cash.Proof.both ℝ _ q56 q241 q842 q862 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1269 q1270 q83
                            have q1272 := @RankCircuits.Cash.Proof.both ℝ _ q344 q703 q777 q870 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1268 q1271 q83
                            have q1273 := @RankCircuits.Cash.Proof.both ℝ _ q636 q705 q885 (RankCircuits.Cash.Proof.node q777 q870) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1267 q1272 q83
                            have q1274 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q494 (⟨65536, 0, 999994⟩) (⟨0, 65536, 999994⟩) rfl
                            have q1275 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q520 (⟨1, 0, 999994⟩) (⟨0, 1, 999994⟩) rfl
                            have q1276 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q211 (⟨256, 0, 999994⟩) (⟨0, 256, 999994⟩) rfl
                            have q1277 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q600 (⟨0, 1, 3999979⟩) (⟨1, 0, 3999979⟩) rfl
                            have q1278 := @RankCircuits.Cash.Proof.both ℝ _ q222 q617 q1123 q1151 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1276 q1277 q83
                            have q1279 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                              (⟨1423664935211, 0, 71427642859⟩) (⟨0, 23999883, 3999979⟩) (⟨248776, 0, 17856⟩) rfl
                            have q1280 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q66 (⟨868924, 0, 999994⟩) (⟨0, 868924, 999994⟩) rfl
                            have q1281 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1279 q1280 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                            have q1282 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨248776, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                            have q1283 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1281 q1278 q1282
                            have q1284 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1283 q1275 q1282
                            have q1285 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1274 q1284 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                            have q1286 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1273 q1285 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                            have q1287 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1264 q1286 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                            have q1290 := fun (q1 : ¬h e / 8 ≤ q e) => have q1023 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q1022 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                              have q1027 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q1010 q1026 (RankCircuits.Cash.L.packD _ _ q1023) :); have q1030 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q1001 q1029 q1027 :); have q1040 := (fun
                              (q997 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q234 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q999)) 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q1000 q229 q1032 q1035 _ _ _ 6 q1003
                              (RankCircuits.Cash.L.refute _ _ q1009) q1030 (RankCircuits.Cash.L.negD _ _ _ q1038 q997) (@Eq.refl Bool true) :); have q1041 := (RankCircuits.Cash.L.negD _ _ _ q1038 (RankCircuits.Cash.L.refute _ _ q1040) :);
                              have q1042 := (@RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q233) q1034) RankCircuits.Cash.Proof.Kind.gt q1041 :);
                              have q1047 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1042 q1043 q1046 :); have q1105 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1047 q1104
                              (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                              have q1168 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1105 q1154 q1167 :);
                              have q1187 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1168 (RankCircuits.Cash.Proof.heqMul _ _ _ q1181 q1186) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                              (@RankCircuits.Cash.Proof.right1 ℝ _ q1184 q1185 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1185) (@RankCircuits.Cash.Proof.aj ℝ _ q1184 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                              have q1211 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q996 q1187 q1210 :);
                              have q1244 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q892 q1211 q1243 :);
                              have q1288 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q710 q1244 q1287 :);
                              have q1289 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q23 q1288 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q1096 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
                              (@Eq.refl Bool true)) q83) :); (RankCircuits.Cash.Proof.hfalse q1289 :)
                            exact Classical.byContradiction q1290)) (δ_pos e).le)
  cover_x _ _ _ hp := ⟨_,rfl,xcover hp⟩
  cover_y _ _ _ hp := ⟨_,rfl,ycover hp⟩
  cover_z _ _ _ hp := ⟨_,rfl,zcover hp⟩
  cols := by
    change P e ^ 200 * (Nat.card Unit) * _ ≤ (Nat.card (Fin (l e)) : ℝ)
    simp
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := e.eps
     let q3 := q2 ^ 100
     let q4 := q3⁻¹
     let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q7 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (l e)) 1 RankCircuits.Cash.Proof.eps
     let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
     let q9 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q8) 1 RankCircuits.Cash.Proof.eps
     let q10 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
     let q11 := q2⁻¹
     let q12 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
     let q13 := RankCircuits.Cash.Proof.pre q11 2000 q12
     let q14 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     let q15 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q14) 1 RankCircuits.Cash.Proof.eps
     let q16 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15
     have q17 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q14
     have q18 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q8
     let q21 := RankCircuits.Cash.Proof.pre q11 4000 RankCircuits.Cash.Proof.eps
     let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     have q23 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
     have q24 := RankCircuits.Cash.Proof.preB q11 _ _ _ 2000 2000 q23
     have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
     let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 2000 RankCircuits.Cash.Proof.eps)
     have q28 := RankCircuits.Cash.Proof.preB q11 _ _ _ 1000 1000 q23
     have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
     let q31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 1000 RankCircuits.Cash.Proof.eps)
     have q32 := RankCircuits.Cash.Proof.preB q11 _ _ _ 500 500 q23
     have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
     let q35 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 500 RankCircuits.Cash.Proof.eps)
     have q36 := RankCircuits.Cash.Proof.preB q11 _ _ _ 250 250 q23
     have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
     let q39 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 250 RankCircuits.Cash.Proof.eps)
     have q40 := RankCircuits.Cash.Proof.preB q11 _ _ _ 240 10 q23
     have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
     let q43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 240 RankCircuits.Cash.Proof.eps)
     have q44 := RankCircuits.Cash.Proof.preB q11 _ _ _ 120 120 q23
     have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
     let q47 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 120 RankCircuits.Cash.Proof.eps)
     have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 60 60 q23) rfl
     let q50 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 60 RankCircuits.Cash.Proof.eps)
     have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 30 30 q23) rfl
     let q53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 30 RankCircuits.Cash.Proof.eps)
     have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 20 10 q23) rfl
     let q56 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 20 RankCircuits.Cash.Proof.eps)
     have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 10 10 q23) rfl
     let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 10 RankCircuits.Cash.Proof.eps)
     have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 5 5 q23) rfl
     let q62 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 5 RankCircuits.Cash.Proof.eps)
     have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 4 1 q23) rfl
     let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 4 RankCircuits.Cash.Proof.eps)
     have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 2 2 q23) rfl
     let q68 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 2 RankCircuits.Cash.Proof.eps)
     have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 1 1 q23) rfl
     have q71 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q6 q2)
     let q77 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q79 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q78
     have q80 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77)
     have q81 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q79 q80
     have q83 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (@RankCircuits.Cash.Proof.normZero ℝ q6) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (And.right (eps_small e)))
     have q84 := RankCircuits.Cash.L.negD _ _ 1 q78 (RankCircuits.Cash.L.packD _ _ q83)
     have q86 := fun (q76 : q2 ≤ 0) => have q82 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q81 q76 :); have q85 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q82) q84 :);
       (RankCircuits.Cash.L.botD _ q85 :)
     have q87 := fun (q70 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q11 1 RankCircuits.Cash.Proof.eps)) 6) => have q75 := (fun (q72 : 0 < q2⁻¹) =>
       have q73 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q2 q2 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)
       (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normAtom ℝ _ q11)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
       (@RankCircuits.Cash.Proof.azr ℝ _ _)) q72 :); have q74 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q73) q70 :); (RankCircuits.Cash.L.botD _ q74 :) :); (Or.elim (And.left (And.right q71)) q75 q86 :)
     have q89 := fun (q67 : RankCircuits.Cash.L.D q68 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q69 _ _ _ (RankCircuits.Cash.L.refute _ _ q87) (RankCircuits.Cash.L.refute _ _ q87) q67 rfl
     have q91 := fun (q64 : RankCircuits.Cash.L.D q65 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q66 _ _ _ (RankCircuits.Cash.L.refute _ _ q89) (RankCircuits.Cash.L.refute _ _ q89) q64 rfl
     have q93 := fun (q61 : RankCircuits.Cash.L.D q62 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q63 _ _ _ (RankCircuits.Cash.L.refute _ _ q91) (RankCircuits.Cash.L.refute _ _ q87) q61 rfl
     have q95 := fun (q58 : RankCircuits.Cash.L.D q59 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q60 _ _ _ (RankCircuits.Cash.L.refute _ _ q93) (RankCircuits.Cash.L.refute _ _ q93) q58 rfl
     have q97 := fun (q55 : RankCircuits.Cash.L.D q56 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q57 _ _ _ (RankCircuits.Cash.L.refute _ _ q95) (RankCircuits.Cash.L.refute _ _ q95) q55 rfl
     have q99 := fun (q52 : RankCircuits.Cash.L.D q53 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q54 _ _ _ (RankCircuits.Cash.L.refute _ _ q97) (RankCircuits.Cash.L.refute _ _ q95) q52 rfl
     have q101 := fun (q49 : RankCircuits.Cash.L.D q50 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q51 _ _ _ (RankCircuits.Cash.L.refute _ _ q99) (RankCircuits.Cash.L.refute _ _ q99) q49 rfl
     have q103 := fun (q46 : RankCircuits.Cash.L.D q47 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q48 _ _ _ (RankCircuits.Cash.L.refute _ _ q101) (RankCircuits.Cash.L.refute _ _ q101) q46 rfl
     have q105 := fun (q42 : RankCircuits.Cash.L.D q43 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q45 _ _ _ (RankCircuits.Cash.L.refute _ _ q103) (RankCircuits.Cash.L.refute _ _ q103) q42 rfl
     have q107 := fun (q38 : RankCircuits.Cash.L.D q39 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _ (RankCircuits.Cash.L.refute _ _ q105) (RankCircuits.Cash.L.refute _ _ q95) q38 rfl
     have q109 := fun (q34 : RankCircuits.Cash.L.D q35 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q37 _ _ _ (RankCircuits.Cash.L.refute _ _ q107) (RankCircuits.Cash.L.refute _ _ q107) q34 rfl
     have q111 := fun (q30 : RankCircuits.Cash.L.D q31 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q33 _ _ _ (RankCircuits.Cash.L.refute _ _ q109) (RankCircuits.Cash.L.refute _ _ q109) q30 rfl
     have q113 := fun (q26 : RankCircuits.Cash.L.D q27 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ (RankCircuits.Cash.L.refute _ _ q111) (RankCircuits.Cash.L.refute _ _ q111) q26 rfl
     have q115 := fun (q20 : RankCircuits.Cash.L.D q22 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q25 _ _ _ (RankCircuits.Cash.L.refute _ _ q113) (RankCircuits.Cash.L.refute _ _ q113) q20 rfl
     have q116 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Nat.cast (l e))
     have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 2 1 q23) rfl
     have q118 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q11 1 _ q68 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q11 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q11)) q69)
       (@RankCircuits.Cash.Proof.normAtom ℝ q6 q11) q117
     have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 3 3 q23) rfl
     have q120 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q118 q119
     have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 6 1 q23) rfl
     have q122 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q120 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q11) q121
     have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 7 7 q23) rfl
     have q124 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q122 q123
     have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 14 1 q23) rfl
     have q126 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q124 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q11) q125
     have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 15 15 q23) rfl
     have q128 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q126 q127
     have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 30 1 q23) rfl
     have q130 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q128 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q11) q129
     have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 31 31 q23) rfl
     have q132 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q130 q131
     have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 62 62 q23) rfl
     have q134 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q132 q133
     have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q11 _ _ _ 124 1 q23) rfl
     have q136 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q134 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q11) q135
     have q137 := RankCircuits.Cash.Proof.preB q11 _ _ _ 125 125 q23
     have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q137 rfl
     have q139 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q136 q138
     have q140 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q139 q37
     have q141 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q140 q33
     have q142 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q141 q29
     have q143 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q142 q25
     have q144 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q145 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q116 (RankCircuits.Cash.Proof.normNeg _ _ _ q143 q144) (@RankCircuits.Cash.Proof.ajs ℝ _ q8 _)
     have q146 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q145 (l_lower e)
     have q147 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q148 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q149 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
     have q150 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q147 q148 q149
     have q151 := RankCircuits.Cash.L.negD _ _ 5 q150 (RankCircuits.Cash.L.packD _ _ q146)
     have q152 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q22
     have q153 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q154 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q153 (@RankCircuits.Cash.Proof.azr ℝ q6 q22)
     have q155 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q156 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q22) 1 RankCircuits.Cash.Proof.eps
     let q157 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q156
     have q158 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q155 (@RankCircuits.Cash.Proof.azr ℝ q6 q157)
     let q159 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9
     let q160 := RankCircuits.Cash.Proof.node q157 q159
     have q162 := fun (q19 : RankCircuits.Cash.L.D q8 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q152 q18 q154 q158 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q115) q19 q151 (@RankCircuits.Cash.L.topD ℝ q6 q160)
       (@Eq.refl Bool true)
     have q163 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q11 1 _ q68 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q11 _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q11)) q69) q66
     have q164 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q163 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q11) q63
     have q165 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q164 q60
     have q166 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q165) q57
     have q167 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q166 q165 q54
     have q168 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q167 q51
     have q169 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q168 q48
     have q170 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q169 q45
     have q171 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q170 q165 q41
     have q172 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q171 q37
     have q173 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q172 q33
     have q174 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q173 q29
     have q175 := RankCircuits.Cash.Proof.preL q11 _ _ _ 2000 (@RankCircuits.Cash.Proof.epsL ℝ q6 q12)
     have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q175 rfl
     have q177 := @RankCircuits.Cash.Proof.normMul ℝ _ (P e ^ 200 :) q4 q27 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12) q14 q174 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q176
     have q178 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q177 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q8 _ q116 q148) (@RankCircuits.Cash.Proof.ajs ℝ _ q14 _)
     have q180 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q181 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q14 q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q153 q180 q149
     have q183 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q184 := @RankCircuits.Cash.Proof.both ℝ _ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q14 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q148 q183 q149
     have q187 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q188 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q189 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q187 q188 q149
     let q191 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q15
     have q193 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
     have q194 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q195 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q196 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
     have q197 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q195 q196
     have q198 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q194 q197)
     have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q23 rfl
     have q200 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q200 rfl
     have q202 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q199 q201 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q203 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q193 q202 q198
     have q204 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q203
     have q205 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨32490356819713668938964, 0, 17856⟩) rfl
     have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32490356819713668938964, 0, 17856⟩) (⟨32490356819713668938964, 0, 17856⟩) q23 rfl
     have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨32490356819713668938964, 0, 17856⟩) (⟨0, 46873676022135600000000, 17856⟩) q200 rfl
     have q208 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q206 q207 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q209 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q204 q205 q208
     let q210 := e.s
     have q211 := RankCircuits.Cash.Proof.preB q210 _ _ _ 15 15 q23
     have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q211 rfl
     let q213 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 15 RankCircuits.Cash.Proof.eps)
     have q214 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q213
     let q215 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 30 RankCircuits.Cash.Proof.eps)
     have q216 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q215
     let q217 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q213) 1 RankCircuits.Cash.Proof.eps
     have q218 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q217 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q219 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q217 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q220 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q215) 1 RankCircuits.Cash.Proof.eps
     let q221 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q220
     have q222 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q219 (@RankCircuits.Cash.Proof.azr ℝ q6 q221)
     have q223 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q214 q216 q212 q218 q222
     have q224 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q223)
     have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 62259200, 0⟩) (⟨0, 62259200, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q220) (@Eq.refl Bool true)
     have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 62259200, 0⟩) (⟨124518400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q217) (@Eq.refl Bool true)
     let q227 := RankCircuits.Cash.Proof.leaf ⟨0, 62259200, 0⟩ q220
     let q228 := RankCircuits.Cash.Proof.leaf ⟨124518400, 0, 0⟩ q217
     have q229 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q225 q226 (@RankCircuits.Cash.Proof.aj ℝ q6 q227 q228)
     have q230 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q209 (RankCircuits.Cash.Proof.heqMul _ _ _ q224 q229) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q227 q228 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q227)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q228) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q231 := RankCircuits.Cash.Proof.preB q210 _ _ _ 1953 1953 q23
     have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q231 rfl
     let q233 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 1953 RankCircuits.Cash.Proof.eps)
     have q234 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q233
     let q235 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 3906 RankCircuits.Cash.Proof.eps)
     have q236 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q235
     let q237 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q233) 1 RankCircuits.Cash.Proof.eps
     have q238 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q237 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q239 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q237 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q240 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q235) 1 RankCircuits.Cash.Proof.eps
     let q241 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q240
     have q242 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q239 (@RankCircuits.Cash.Proof.azr ℝ q6 q241)
     have q243 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q234 q236 q232 q238 q242
     have q244 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q243)
     have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 486400, 0⟩) (⟨0, 486400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q240) (@Eq.refl Bool true)
     have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 486400, 0⟩) (⟨972800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q237) (@Eq.refl Bool true)
     let q247 := RankCircuits.Cash.Proof.leaf ⟨0, 486400, 0⟩ q240
     have q248 := @RankCircuits.Cash.Proof.aj ℝ q6 q247 (RankCircuits.Cash.Proof.leaf ⟨972800, 0, 0⟩ q237)
     have q249 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q245 q246 q248
     have q250 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q230 (RankCircuits.Cash.Proof.heqMul _ _ _ q244 q249) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q247 _ _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q247) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q210 _ _ _ 1 1 q23) rfl
     let q252 := RankCircuits.Cash.Proof.pre q210 1 RankCircuits.Cash.Proof.eps
     let q253 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q252
     have q254 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q253
     let q255 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 2 RankCircuits.Cash.Proof.eps)
     have q256 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q255
     let q257 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q253) 1 RankCircuits.Cash.Proof.eps
     have q258 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q257 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q259 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q257 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q260 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q255) 1 RankCircuits.Cash.Proof.eps
     let q261 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q260
     have q262 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q259 (@RankCircuits.Cash.Proof.azr ℝ q6 q261)
     have q263 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q254 q256 q251 q258 q262
     have q264 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q263)
     have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 498073600, 0⟩) (⟨0, 498073600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q260) (@Eq.refl Bool true)
     have q266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 498073600, 0⟩) (⟨996147200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q257) rfl
     let q267 := RankCircuits.Cash.Proof.leaf ⟨0, 498073600, 0⟩ q260
     have q268 := @RankCircuits.Cash.Proof.aj ℝ q6 q267 (RankCircuits.Cash.Proof.leaf ⟨996147200, 0, 0⟩ q257)
     have q269 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q265 q266 q268
     let q271 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q62) 1 RankCircuits.Cash.Proof.eps
     let q272 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q271
     let q273 := RankCircuits.Cash.Proof.pre (Real.log q11) 1 RankCircuits.Cash.Proof.eps
     let q274 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q273
     let q275 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q65) 1 RankCircuits.Cash.Proof.eps
     let q276 := RankCircuits.Cash.Proof.node q272 (RankCircuits.Cash.Proof.node q274 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q275))
     have q277 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q65
     have q278 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q62
     have q279 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Real.log q11)
     have q280 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q11) q279
     let q281 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q275
     let q282 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q273
     have q283 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q273 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q284 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q275 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q285 := @RankCircuits.Cash.Proof.both ℝ _ q274 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q275) q282 q281 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q283 q284 q149
     have q286 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q285 (@RankCircuits.Cash.Proof.azr ℝ q6 q272)
     have q287 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q277 q280 q278 q63 (@RankCircuits.Cash.Proof.ajs ℝ q6 q281 q282) q286
     have q288 := @RankCircuits.Cash.L.weaken ℝ _ q62 1 3 rfl (RankCircuits.Cash.L.refute _ _ q93)
     have q290 := fun (q270 : RankCircuits.Cash.L.D q276 3) => RankCircuits.Cash.L.orClash _ _ _ _ q287 q288 q270
     have q291 := @RankCircuits.Cash.L.unpackD ℝ q6 q276 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q290)
     have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨400, 0, 0⟩) (⟨400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q271) (@Eq.refl Bool true)
     have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨400, 0, 0⟩) (⟨0, 400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q273) (@Eq.refl Bool true)
     have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨400, 0, 0⟩) (⟨0, 400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q275) (@Eq.refl Bool true)
     let q295 := RankCircuits.Cash.Proof.leaf ⟨0, 400, 0⟩ q273
     let q296 := RankCircuits.Cash.Proof.leaf ⟨0, 400, 0⟩ q275
     have q297 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q293 q294 (@RankCircuits.Cash.Proof.aj ℝ q6 q295 q296)
     let q298 := RankCircuits.Cash.Proof.leaf ⟨400, 0, 0⟩ q271
     have q299 := @RankCircuits.Cash.Proof.aj ℝ q6 q298 (RankCircuits.Cash.Proof.node q295 q296)
     have q300 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q292 q297 q299
     have q301 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q264 q269) (RankCircuits.Cash.Proof.heqMul _ _ _ q291 q300) (@RankCircuits.Cash.Proof.left0 ℝ _ q267 _ _ _ _
       (@RankCircuits.Cash.Proof.right0 ℝ _ q298 _ q267 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q267 q298) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q303 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q237
     let q304 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 1952 RankCircuits.Cash.Proof.eps)
     let q305 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q304) 1 RankCircuits.Cash.Proof.eps
     let q306 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q257
     let q307 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q303 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q305)) q306
     have q308 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q304
     have q309 := RankCircuits.Cash.Proof.preB q210 _ _ _ 1952 1 q23
     have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q309 rfl
     let q311 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q305
     let q312 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q257
     have q313 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q257 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q314 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q305 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q315 := @RankCircuits.Cash.Proof.left1 ℝ _ q303 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q305) q311 RankCircuits.Cash.Proof.z q303 q314 (@RankCircuits.Cash.Proof.azr ℝ q6 q303)
     have q316 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q315 q313 (@RankCircuits.Cash.Proof.azr ℝ q6 q303)
     have q317 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q308 q254 q234 q310 (@RankCircuits.Cash.Proof.aj ℝ q6 q311 q312) q316
     have q320 := RankCircuits.Cash.Proof.preB q210 _ _ _ 976 976 q23
     have q321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q320 rfl
     let q323 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 976 RankCircuits.Cash.Proof.eps)
     have q324 := RankCircuits.Cash.Proof.preB q210 _ _ _ 488 488 q23
     have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q324 rfl
     let q327 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 488 RankCircuits.Cash.Proof.eps)
     have q328 := RankCircuits.Cash.Proof.preB q210 _ _ _ 244 244 q23
     have q329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q328 rfl
     let q331 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 244 RankCircuits.Cash.Proof.eps)
     have q332 := RankCircuits.Cash.Proof.preB q210 _ _ _ 122 122 q23
     have q333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q332 rfl
     let q335 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 122 RankCircuits.Cash.Proof.eps)
     have q336 := RankCircuits.Cash.Proof.preB q210 _ _ _ 61 61 q23
     have q337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q336 rfl
     let q339 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 61 RankCircuits.Cash.Proof.eps)
     have q340 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q210 _ _ _ 60 1 q23) rfl
     let q342 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 60 RankCircuits.Cash.Proof.eps)
     have q343 := RankCircuits.Cash.Proof.preB q210 _ _ _ 30 30 q23
     have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q343 rfl
     have q347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q210 _ _ _ 14 1 q23) rfl
     let q349 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 14 RankCircuits.Cash.Proof.eps)
     have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q210 _ _ _ 7 7 q23) rfl
     let q352 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 7 RankCircuits.Cash.Proof.eps)
     have q353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q210 _ _ _ 6 1 q23) rfl
     let q355 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 6 RankCircuits.Cash.Proof.eps)
     have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q210 _ _ _ 3 3 q23) rfl
     let q358 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 3 RankCircuits.Cash.Proof.eps)
     have q359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q210 _ _ _ 2 1 q23) rfl
     have q361 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q149
     have q362 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q210) q361 (@RankCircuits.Cash.Proof.azr ℝ q6 q253)
     have q363 := And.right (And.right (And.right (And.right (eps_small e))))
     have q364 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q362 q363
     have q366 := fun (q360 : RankCircuits.Cash.L.D q255 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q251 1 1 _ (RankCircuits.Cash.L.packD _ _ q364) (RankCircuits.Cash.L.packD _ _ q364) q360 rfl
     have q368 := fun (q357 : RankCircuits.Cash.L.D q358 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q359 _ 1 _ (RankCircuits.Cash.L.refute _ _ q366) (RankCircuits.Cash.L.packD _ _ q364) q357 rfl
     have q370 := fun (q354 : RankCircuits.Cash.L.D q355 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q356 _ _ _ (RankCircuits.Cash.L.refute _ _ q368) (RankCircuits.Cash.L.refute _ _ q368) q354 rfl
     have q372 := fun (q351 : RankCircuits.Cash.L.D q352 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q353 _ 1 _ (RankCircuits.Cash.L.refute _ _ q370) (RankCircuits.Cash.L.packD _ _ q364) q351 rfl
     have q374 := fun (q348 : RankCircuits.Cash.L.D q349 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q350 _ _ _ (RankCircuits.Cash.L.refute _ _ q372) (RankCircuits.Cash.L.refute _ _ q372) q348 rfl
     have q376 := fun (q346 : RankCircuits.Cash.L.D q213 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q347 _ 1 _ (RankCircuits.Cash.L.refute _ _ q374) (RankCircuits.Cash.L.packD _ _ q364) q346 rfl
     have q378 := fun (q345 : RankCircuits.Cash.L.D q215 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q212 _ _ _ (RankCircuits.Cash.L.refute _ _ q376) (RankCircuits.Cash.L.refute _ _ q376) q345 rfl
     have q380 := fun (q341 : RankCircuits.Cash.L.D q342 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q344 _ _ _ (RankCircuits.Cash.L.refute _ _ q378) (RankCircuits.Cash.L.refute _ _ q378) q341 rfl
     have q382 := fun (q338 : RankCircuits.Cash.L.D q339 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q340 _ 1 _ (RankCircuits.Cash.L.refute _ _ q380) (RankCircuits.Cash.L.packD _ _ q364) q338 rfl
     have q384 := fun (q334 : RankCircuits.Cash.L.D q335 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q337 _ _ _ (RankCircuits.Cash.L.refute _ _ q382) (RankCircuits.Cash.L.refute _ _ q382) q334 rfl
     have q386 := fun (q330 : RankCircuits.Cash.L.D q331 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q333 _ _ _ (RankCircuits.Cash.L.refute _ _ q384) (RankCircuits.Cash.L.refute _ _ q384) q330 rfl
     have q388 := fun (q326 : RankCircuits.Cash.L.D q327 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q329 _ _ _ (RankCircuits.Cash.L.refute _ _ q386) (RankCircuits.Cash.L.refute _ _ q386) q326 rfl
     have q390 := fun (q322 : RankCircuits.Cash.L.D q323 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q325 _ _ _ (RankCircuits.Cash.L.refute _ _ q388) (RankCircuits.Cash.L.refute _ _ q388) q322 rfl
     have q392 := fun (q319 : RankCircuits.Cash.L.D q304 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q321 _ _ _ (RankCircuits.Cash.L.refute _ _ q390) (RankCircuits.Cash.L.refute _ _ q390) q319 rfl
     have q394 := fun (q318 : RankCircuits.Cash.L.D q233 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q310 _ 1 _ (RankCircuits.Cash.L.refute _ _ q392) (RankCircuits.Cash.L.packD _ _ q364) q318 rfl
     have q395 := @RankCircuits.Cash.L.weaken ℝ _ q233 1 3 rfl (RankCircuits.Cash.L.refute _ _ q394)
     have q397 := fun (q302 : RankCircuits.Cash.L.D q307 3) => RankCircuits.Cash.L.orClash _ _ _ _ q317 q395 q302
     have q398 := @RankCircuits.Cash.L.unpackD ℝ q6 q307 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q397)
     have q399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 972800, 0⟩) (⟨972800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q257) rfl
     have q400 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 972800, 0⟩) (⟨0, 972800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q237) rfl
     have q401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 972800, 0⟩) (⟨972800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q305) (@Eq.refl Bool true)
     let q402 := RankCircuits.Cash.Proof.leaf ⟨0, 972800, 0⟩ q237
     let q403 := RankCircuits.Cash.Proof.leaf ⟨972800, 0, 0⟩ q305
     have q404 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q400 q401 (@RankCircuits.Cash.Proof.aj ℝ q6 q402 q403)
     have q405 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q402 q403) (RankCircuits.Cash.Proof.leaf ⟨972800, 0, 0⟩ q257)
     have q406 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q404 q399 q405
     let q408 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 15625 RankCircuits.Cash.Proof.eps)
     let q409 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q408) 1 RankCircuits.Cash.Proof.eps
     let q410 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q409
     let q411 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 15624 RankCircuits.Cash.Proof.eps)
     let q412 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q411) 1 RankCircuits.Cash.Proof.eps
     let q413 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q410 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q412)) q306
     have q414 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q411
     have q415 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q408
     have q416 := RankCircuits.Cash.Proof.preB q210 _ _ _ 15624 1 q23
     have q417 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q416 rfl
     let q418 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q412
     have q419 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q412 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q420 := @RankCircuits.Cash.Proof.left1 ℝ _ q410 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q412) q418 RankCircuits.Cash.Proof.z q410 q419 (@RankCircuits.Cash.Proof.azr ℝ q6 q410)
     have q421 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q420 q313 (@RankCircuits.Cash.Proof.azr ℝ q6 q410)
     have q422 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q414 q254 q415 q417 (@RankCircuits.Cash.Proof.aj ℝ q6 q418 q312) q421
     have q425 := RankCircuits.Cash.Proof.preB q210 _ _ _ 7812 7812 q23
     have q426 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q425 rfl
     let q428 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 7812 RankCircuits.Cash.Proof.eps)
     have q429 := RankCircuits.Cash.Proof.preB q210 _ _ _ 3906 3906 q23
     have q430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q429 rfl
     have q433 := fun (q431 : RankCircuits.Cash.L.D q235 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q232 _ _ _ (RankCircuits.Cash.L.refute _ _ q394) (RankCircuits.Cash.L.refute _ _ q394) q431 rfl
     have q435 := fun (q427 : RankCircuits.Cash.L.D q428 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q430 _ _ _ (RankCircuits.Cash.L.refute _ _ q433) (RankCircuits.Cash.L.refute _ _ q433) q427 rfl
     have q437 := fun (q424 : RankCircuits.Cash.L.D q411 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q426 _ _ _ (RankCircuits.Cash.L.refute _ _ q435) (RankCircuits.Cash.L.refute _ _ q435) q424 rfl
     have q439 := fun (q423 : RankCircuits.Cash.L.D q408 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q417 _ 1 _ (RankCircuits.Cash.L.refute _ _ q437) (RankCircuits.Cash.L.packD _ _ q364) q423 rfl
     have q440 := @RankCircuits.Cash.L.weaken ℝ _ q408 1 3 rfl (RankCircuits.Cash.L.refute _ _ q439)
     have q442 := fun (q407 : RankCircuits.Cash.L.D q413 3) => RankCircuits.Cash.L.orClash _ _ _ _ q422 q440 q407
     have q443 := @RankCircuits.Cash.L.unpackD ℝ q6 q413 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q442)
     have q444 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 121600, 0⟩) (⟨121600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q257) rfl
     have q445 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 121600, 0⟩) (⟨0, 121600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q409) (@Eq.refl Bool true)
     have q446 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 121600, 0⟩) (⟨121600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q412) (@Eq.refl Bool true)
     let q447 := RankCircuits.Cash.Proof.leaf ⟨0, 121600, 0⟩ q409
     let q448 := RankCircuits.Cash.Proof.leaf ⟨121600, 0, 0⟩ q412
     have q449 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q445 q446 (@RankCircuits.Cash.Proof.aj ℝ q6 q447 q448)
     have q450 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q447 q448) (RankCircuits.Cash.Proof.leaf ⟨121600, 0, 0⟩ q257)
     have q451 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q449 q444 q450
     have q452 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q257 (⟨972800, 0, 0⟩) (⟨121600, 0, 0⟩) (⟨1094400, 0, 0⟩) rfl
     let q453 := RankCircuits.Cash.Proof.node q402 q447
     have q454 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q402 q447) (@RankCircuits.Cash.Proof.aj ℝ q6 q453 q403)
     let q455 := RankCircuits.Cash.Proof.node q453 q403
     have q456 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q454 (@RankCircuits.Cash.Proof.aj ℝ q6 q455 q448)
     let q457 := RankCircuits.Cash.Proof.leaf ⟨1094400, 0, 0⟩ q257
     have q458 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q455 q448) q457
     have q459 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q456 q452 q458
     have q460 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q398 q406) (RankCircuits.Cash.Proof.heqMul _ _ _ q443 q451) q459
     let q462 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps)
     let q463 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q462) 1 RankCircuits.Cash.Proof.eps
     let q464 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q463
     let q465 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
     let q466 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q465) 1 RankCircuits.Cash.Proof.eps
     let q467 := RankCircuits.Cash.Proof.pre (Real.log q2) 1 RankCircuits.Cash.Proof.eps
     let q468 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q467
     let q469 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q464 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q466)) q468
     have q470 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q465
     have q471 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q462
     have q472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q23) rfl
     have q473 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Real.log q2)
     have q474 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q473
     let q475 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q466
     let q476 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q467
     have q477 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q467 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q478 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q466 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q479 := @RankCircuits.Cash.Proof.left1 ℝ _ q464 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q466) q475 RankCircuits.Cash.Proof.z q464 q478 (@RankCircuits.Cash.Proof.azr ℝ q6 q464)
     have q480 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q479 q477 (@RankCircuits.Cash.Proof.azr ℝ q6 q464)
     have q481 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q470 q474 q471 q472 (@RankCircuits.Cash.Proof.aj ℝ q6 q475 q476) q480
     have q484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q23) rfl
     have q486 := fun (q483 : RankCircuits.Cash.L.D q465 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q484 1 1 _ (RankCircuits.Cash.L.packD _ _ q83) (RankCircuits.Cash.L.packD _ _ q83) q483 rfl
     have q488 := fun (q482 : RankCircuits.Cash.L.D q462 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q472 _ 1 _ (RankCircuits.Cash.L.refute _ _ q486) (RankCircuits.Cash.L.packD _ _ q83) q482 rfl
     have q489 := @RankCircuits.Cash.L.weaken ℝ _ q462 1 3 rfl (RankCircuits.Cash.L.refute _ _ q488)
     have q491 := fun (q461 : RankCircuits.Cash.L.D q469 3) => RankCircuits.Cash.L.orClash _ _ _ _ q481 q489 q461
     have q492 := @RankCircuits.Cash.L.unpackD ℝ q6 q469 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q491)
     have q493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q467) rfl
     have q494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q463) (@Eq.refl Bool true)
     have q495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q466) (@Eq.refl Bool true)
     let q496 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q463
     let q497 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q466
     have q498 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q494 q495 (@RankCircuits.Cash.Proof.aj ℝ q6 q496 q497)
     let q499 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q467
     have q500 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q496 q497) q499
     have q501 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q498 q493 q500
     let q502 := RankCircuits.Cash.Proof.node q453 q496
     have q503 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q453 q496) (@RankCircuits.Cash.Proof.aj ℝ q6 q502 q403)
     let q504 := RankCircuits.Cash.Proof.node q502 q403
     have q505 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q503 (@RankCircuits.Cash.Proof.aj ℝ q6 q504 q448)
     let q506 := RankCircuits.Cash.Proof.node q504 q448
     have q507 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q505 (@RankCircuits.Cash.Proof.aj ℝ q6 q506 q497)
     let q508 := RankCircuits.Cash.Proof.node q457 q499
     have q509 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q506 q497) q508
     have q510 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q507 (@RankCircuits.Cash.Proof.aj ℝ q6 q457 q499) q509
     have q511 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q460 (RankCircuits.Cash.Proof.heqMul _ _ _ q492 q501) q510
     have q512 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q323
     let q513 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q323) 1 RankCircuits.Cash.Proof.eps
     have q514 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q513 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q515 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q513 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q516 := @RankCircuits.Cash.Proof.left1 ℝ _ q311 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q513) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q513) RankCircuits.Cash.Proof.z q311 q515 (@RankCircuits.Cash.Proof.azr ℝ q6 q311)
     have q517 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q512 q308 q321 q514 q516
     have q518 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q517)
     have q519 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 972800, 0⟩) (⟨0, 972800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q305) rfl
     have q520 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 972800, 0⟩) (⟨1945600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q513) (@Eq.refl Bool true)
     let q521 := RankCircuits.Cash.Proof.leaf ⟨1945600, 0, 0⟩ q513
     have q522 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 972800, 0⟩ q305) q521
     have q523 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q519 q520 q522
     have q524 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q27
     let q525 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q27) 1 RankCircuits.Cash.Proof.eps
     have q526 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q525 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q527 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q525 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q528 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q525
     have q529 := @RankCircuits.Cash.Proof.left1 ℝ _ q157 q528 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q525) RankCircuits.Cash.Proof.z q157 q527 (@RankCircuits.Cash.Proof.azr ℝ q6 q157)
     have q530 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q524 q152 q25 q526 q529
     have q531 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q530)
     have q532 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q518 q523) q531 (@RankCircuits.Cash.Proof.both ℝ _ _ q521 q157 q528 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q157)
       (@RankCircuits.Cash.Proof.ajs ℝ _ q521 q528) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q533 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q305 (⟨972800, 0, 0⟩) (⟨0, 972800, 0⟩) rfl
     have q534 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 972800, 0⟩ q305) q157 q403 RankCircuits.Cash.Proof.z q157 q533 (@RankCircuits.Cash.Proof.azl ℝ q6 q157)
     have q535 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q534 (@RankCircuits.Cash.Proof.aj ℝ q6 q502 q157)
     let q536 := RankCircuits.Cash.Proof.node q502 q157
     have q537 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q535 (@RankCircuits.Cash.Proof.aj ℝ q6 q536 q448)
     let q538 := RankCircuits.Cash.Proof.node q497 q521
     have q539 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q497 q521) (@RankCircuits.Cash.Proof.aj ℝ q6 q528 q538)
     let q540 := RankCircuits.Cash.Proof.node q536 q448
     let q541 := RankCircuits.Cash.Proof.node q528 q538
     have q542 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q537 q539 (@RankCircuits.Cash.Proof.aj ℝ q6 q540 q541)
     have q543 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q540 q541) q508
     have q544 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q542 q543
     have q545 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q511 q532 q544
     let q546 := RankCircuits.Cash.Proof.node q267 q298
     let q547 := RankCircuits.Cash.Proof.node q546 q536
     have q548 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q546 q536) (@RankCircuits.Cash.Proof.aj ℝ q6 q547 q448)
     let q549 := RankCircuits.Cash.Proof.node q521 q296
     have q550 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q296 q521) (@RankCircuits.Cash.Proof.aj ℝ q6 q497 q549)
     let q551 := RankCircuits.Cash.Proof.node q528 q295
     let q552 := RankCircuits.Cash.Proof.node q497 q549
     have q553 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q295 q528) q550 (@RankCircuits.Cash.Proof.aj ℝ q6 q551 q552)
     let q554 := RankCircuits.Cash.Proof.node q547 q448
     let q555 := RankCircuits.Cash.Proof.node q551 q552
     have q556 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q548 q553 (@RankCircuits.Cash.Proof.aj ℝ q6 q554 q555)
     have q557 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q257 (⟨996147200, 0, 0⟩) (⟨1094400, 0, 0⟩) (⟨997241600, 0, 0⟩) rfl
     let q558 := RankCircuits.Cash.Proof.leaf ⟨997241600, 0, 0⟩ q257
     have q559 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q557 (@RankCircuits.Cash.Proof.aj ℝ q6 q558 q499)
     have q560 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q554 q555) (RankCircuits.Cash.Proof.node q558 q499)
     have q561 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q556 q559 q560
     have q562 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q301 q545 q561
     have q563 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q352
     have q564 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q349
     let q565 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q352) 1 RankCircuits.Cash.Proof.eps
     have q566 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q565 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q567 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q565 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q568 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q349) 1 RankCircuits.Cash.Proof.eps
     let q569 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q568
     have q570 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q567 (@RankCircuits.Cash.Proof.azr ℝ q6 q569)
     have q571 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q563 q564 q350 q566 q570
     have q572 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q571)
     have q573 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 124518400, 0⟩) (⟨0, 124518400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q568) (@Eq.refl Bool true)
     have q574 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 124518400, 0⟩) (⟨249036800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q565) (@Eq.refl Bool true)
     let q575 := RankCircuits.Cash.Proof.leaf ⟨0, 124518400, 0⟩ q568
     let q576 := RankCircuits.Cash.Proof.leaf ⟨249036800, 0, 0⟩ q565
     have q577 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q573 q574 (@RankCircuits.Cash.Proof.aj ℝ q6 q575 q576)
     have q578 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q428
     let q579 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q428) 1 RankCircuits.Cash.Proof.eps
     have q580 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q579 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q581 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q579 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q582 := @RankCircuits.Cash.Proof.left1 ℝ _ q418 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q579) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q579) RankCircuits.Cash.Proof.z q418 q581 (@RankCircuits.Cash.Proof.azr ℝ q6 q418)
     have q583 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q578 q414 q426 q580 q582
     have q584 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q583)
     have q585 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 121600, 0⟩) (⟨0, 121600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q412) rfl
     have q586 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 121600, 0⟩) (⟨243200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q579) (@Eq.refl Bool true)
     let q587 := RankCircuits.Cash.Proof.leaf ⟨0, 121600, 0⟩ q412
     let q588 := RankCircuits.Cash.Proof.leaf ⟨243200, 0, 0⟩ q579
     have q589 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q585 q586 (@RankCircuits.Cash.Proof.aj ℝ q6 q587 q588)
     have q590 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q47
     have q591 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q43
     let q592 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q47) 1 RankCircuits.Cash.Proof.eps
     have q593 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q592 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q594 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q592 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q595 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q43) 1 RankCircuits.Cash.Proof.eps
     let q596 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q595
     have q597 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q594 (@RankCircuits.Cash.Proof.azr ℝ q6 q596)
     have q598 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q590 q591 q45 q593 q597
     have q599 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q598)
     have q600 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q595) (@Eq.refl Bool true)
     have q601 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q592) (@Eq.refl Bool true)
     let q602 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q595
     have q603 := @RankCircuits.Cash.Proof.aj ℝ q6 q602 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q592)
     have q604 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q600 q601 q603
     have q605 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q584 q589) (RankCircuits.Cash.Proof.heqMul _ _ _ q599 q604) (@RankCircuits.Cash.Proof.left0 ℝ _ q587 q588 _ _ _
       (@RankCircuits.Cash.Proof.right0 ℝ _ q602 _ q587 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q587 q602) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q588))
     have q606 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q50
     let q607 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q50) 1 RankCircuits.Cash.Proof.eps
     have q608 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q607 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q609 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q607 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q610 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q592)
     have q611 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q609 q610
     have q612 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q606 q590 q48 q608 q611
     have q613 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q612)
     have q614 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q592) rfl
     have q615 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q607) (@Eq.refl Bool true)
     let q616 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q607
     have q617 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q592) q616
     have q618 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q614 q615 q617
     have q619 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q592 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
     let q620 := RankCircuits.Cash.Proof.node q587 q602
     have q621 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q619 (@RankCircuits.Cash.Proof.azr ℝ q6 q620)
     have q622 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q621 (@RankCircuits.Cash.Proof.aj ℝ q6 q620 q616)
     have q623 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q620 q616) q588
     have q624 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q622 q623
     have q625 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q605 (RankCircuits.Cash.Proof.heqMul _ _ _ q613 q618) q624
     let q627 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q339) 1 RankCircuits.Cash.Proof.eps
     let q628 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q627
     let q629 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q342) 1 RankCircuits.Cash.Proof.eps
     let q630 := RankCircuits.Cash.Proof.node q628 (RankCircuits.Cash.Proof.node q306 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q629))
     have q631 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q342
     have q632 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q339
     let q633 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q629
     have q634 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q629 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q635 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q313 q634 q149
     have q636 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q635 (@RankCircuits.Cash.Proof.azr ℝ q6 q628)
     have q637 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q631 q254 q632 q340 (@RankCircuits.Cash.Proof.ajs ℝ q6 q633 q312) q636
     have q638 := @RankCircuits.Cash.L.weaken ℝ _ q339 1 3 rfl (RankCircuits.Cash.L.refute _ _ q382)
     have q640 := fun (q626 : RankCircuits.Cash.L.D q630 3) => RankCircuits.Cash.L.orClash _ _ _ _ q637 q638 q626
     have q641 := @RankCircuits.Cash.L.unpackD ℝ q6 q630 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q640)
     have q642 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 31129600, 0⟩) (⟨0, 31129600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q627) (@Eq.refl Bool true)
     have q643 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 31129600, 0⟩) (⟨31129600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q257) rfl
     have q644 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 31129600, 0⟩) (⟨31129600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q629) rfl
     have q645 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q643 q644 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q646 := RankCircuits.Cash.Proof.leaf ⟨0, 31129600, 0⟩ q627
     let q647 := RankCircuits.Cash.Proof.leaf ⟨31129600, 0, 0⟩ q629
     have q648 := @RankCircuits.Cash.Proof.aj ℝ q6 q646 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨31129600, 0, 0⟩ q257) q647)
     have q649 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q642 q645 q648
     have q650 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q625 (RankCircuits.Cash.Proof.heqMul _ _ _ q641 q649) (@RankCircuits.Cash.Proof.both ℝ _ _ q588 q646 _ _ _ _
       (@RankCircuits.Cash.Proof.left0 ℝ _ q620 q616 q646 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q620 q646) (@RankCircuits.Cash.Proof.aj ℝ _ _ q616)) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q647 q588 _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ q588 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q647)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q651 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q572 q577) q650 (@RankCircuits.Cash.Proof.both ℝ _ q575 q576 _ _ _ _ _
       (@RankCircuits.Cash.Proof.right0 ℝ _ _ q616 q575 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q575 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q616)) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q647 q576 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q576 q647)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q652 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q412 (⟨121600, 0, 0⟩) (⟨0, 121600, 0⟩) rfl
     have q653 := @RankCircuits.Cash.Proof.right0 ℝ _ q587 q602 q448 RankCircuits.Cash.Proof.z q602 q652 (@RankCircuits.Cash.Proof.azl ℝ q6 q602)
     let q654 := RankCircuits.Cash.Proof.node q602 q646
     have q655 := @RankCircuits.Cash.Proof.right0 ℝ _ q620 q646 q448 q602 q654 q653 (@RankCircuits.Cash.Proof.aj ℝ q6 q602 q646)
     have q656 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q655 (@RankCircuits.Cash.Proof.aj ℝ q6 q575 q654)
     let q657 := RankCircuits.Cash.Proof.node q575 q654
     have q658 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q656 (@RankCircuits.Cash.Proof.aj ℝ q6 q547 q657)
     let q659 := RankCircuits.Cash.Proof.node q521 q616
     have q660 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q521 q616) (@RankCircuits.Cash.Proof.aj ℝ q6 q659 q296)
     let q661 := RankCircuits.Cash.Proof.node q659 q296
     have q662 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q660 (@RankCircuits.Cash.Proof.aj ℝ q6 q497 q661)
     let q663 := RankCircuits.Cash.Proof.node q497 q661
     have q664 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q662 (@RankCircuits.Cash.Proof.aj ℝ q6 q551 q663)
     have q665 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q658 q664 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q666 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q257 (⟨997241600, 0, 0⟩) (⟨31129600, 0, 0⟩) (⟨1028371200, 0, 0⟩) rfl
     let q667 := RankCircuits.Cash.Proof.leaf ⟨1028371200, 0, 0⟩ q257
     have q668 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q666 (@RankCircuits.Cash.Proof.aj ℝ q6 q588 q667)
     let q669 := RankCircuits.Cash.Proof.node q647 q576
     let q670 := RankCircuits.Cash.Proof.node q588 q667
     let q671 := RankCircuits.Cash.Proof.node q499 q669
     have q672 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q668 (@RankCircuits.Cash.Proof.aj ℝ q6 q499 q669) (@RankCircuits.Cash.Proof.aj ℝ q6 q670 q671)
     let q673 := RankCircuits.Cash.Proof.node q670 q671
     have q674 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q547 q657) (RankCircuits.Cash.Proof.node q551 q663)) q673
     have q675 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q665 q672 q674
     have q676 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q562 q651 q675
     have q677 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q237 (⟨972800, 0, 0⟩) (⟨0, 972800, 0⟩) rfl
     have q678 := @RankCircuits.Cash.Proof.right0 ℝ _ q402 q447 (RankCircuits.Cash.Proof.leaf ⟨972800, 0, 0⟩ q237) RankCircuits.Cash.Proof.z q447 q677 (@RankCircuits.Cash.Proof.azl ℝ q6 q447)
     have q679 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q678 (@RankCircuits.Cash.Proof.aj ℝ q6 q447 q496)
     let q680 := RankCircuits.Cash.Proof.node q447 q496
     have q681 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q679 (@RankCircuits.Cash.Proof.aj ℝ q6 q680 q157)
     let q682 := RankCircuits.Cash.Proof.node q680 q157
     have q683 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q681 (@RankCircuits.Cash.Proof.aj ℝ q6 q546 q682)
     let q684 := RankCircuits.Cash.Proof.node q546 q682
     have q685 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q683 (@RankCircuits.Cash.Proof.aj ℝ q6 q684 q657)
     let q686 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨32490356819713668938964, 0, 17856⟩ RankCircuits.Cash.Proof.eps) q227) q247
     let q687 := RankCircuits.Cash.Proof.node q684 q657
     have q688 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q685 (@RankCircuits.Cash.Proof.aj ℝ q6 q686 q687)
     let q689 := RankCircuits.Cash.Proof.node q295 q228
     have q690 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q228 q295) (@RankCircuits.Cash.Proof.aj ℝ q6 q528 q689)
     let q691 := RankCircuits.Cash.Proof.node q528 q689
     have q692 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 46873676022135600000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q691
     have q693 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q690 q692
     let q694 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 46873676022135600000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q691
     have q695 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q693 (@RankCircuits.Cash.Proof.aj ℝ q6 q694 q663)
     have q696 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q688 q695 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q697 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q686 q687) (RankCircuits.Cash.Proof.node q694 q663)) q673
     have q698 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q696 q697
     have q699 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q250 q676 q698
     have q700 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 12 12 q23) rfl
     let q701 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 12 RankCircuits.Cash.Proof.eps)
     have q702 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q701
     let q703 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 24 RankCircuits.Cash.Proof.eps)
     have q704 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q703
     let q705 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q701) 1 RankCircuits.Cash.Proof.eps
     have q706 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q705 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q707 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q705 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q708 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q703) 1 RankCircuits.Cash.Proof.eps
     let q709 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q708
     have q710 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q707 (@RankCircuits.Cash.Proof.azr ℝ q6 q709)
     have q711 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q702 q704 q700 q706 q710
     have q712 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q711)
     have q713 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q708) (@Eq.refl Bool true)
     have q714 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q705) (@Eq.refl Bool true)
     let q715 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q708
     let q716 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q705
     have q717 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q713 q714 (@RankCircuits.Cash.Proof.aj ℝ q6 q715 q716)
     have q718 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
     have q719 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q720 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q721 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q719 q720
     have q722 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q194 q721)
     have q723 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q724 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q719 q723 q149
     have q725 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q23 rfl
     have q726 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q200 rfl
     have q727 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q725 q726 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q728 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q718 q727 (RankCircuits.Cash.L.negD _ _ 1 q724 q722)
     have q729 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q730 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
       (⟨50000000, 0, 34657358⟩) rfl
     have q731 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q729 q730 q149
     have q732 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q731 q728)
     have q733 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32490356819713668938964, 0, 17856⟩) (⟨0, 32490356819713668938964, 17856⟩) q23 rfl
     have q734 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨32490356819713668938964, 0, 17856⟩) (⟨46873676698379800000000, 0, 17856⟩) q200 rfl
     have q735 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q733 q734 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q736 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q732 q205 q735
     have q737 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q712 q717) q736 (@RankCircuits.Cash.Proof.left0 ℝ _ q715 q716 _ _ _
       (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q715 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q715 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q716))
     have q738 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl
     have q739 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q23) rfl
     have q740 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q463 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q741 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 6 RankCircuits.Cash.Proof.eps)
     have q742 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q741
     have q743 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q463 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q744 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q741) 1 RankCircuits.Cash.Proof.eps
     let q745 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q744
     have q746 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q743 (@RankCircuits.Cash.Proof.azl ℝ q6 q745)
     have q747 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q471 q742 q739 q740 q746
     have q748 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q744 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q749 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q743 q748 q149
     have q750 := RankCircuits.Cash.L.negD _ _ 4 q749 (RankCircuits.Cash.L.packD _ _ q747)
     have q751 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q463) rfl
     have q752 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q744) rfl
     let q753 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q744
     have q754 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q751 q752 (@RankCircuits.Cash.Proof.aj ℝ q6 q464 q753)
     have q755 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q738 q754 q750
     have q756 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q464 q753) RankCircuits.Cash.Proof.Kind.eq q755
     have q757 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q463) rfl
     have q758 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q744) rfl
     let q759 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q463
     let q760 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q744
     have q761 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q757 q758 (@RankCircuits.Cash.Proof.aj ℝ q6 q759 q760)
     have q762 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q331
     have q763 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q327
     let q764 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q331) 1 RankCircuits.Cash.Proof.eps
     have q765 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q764 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q766 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q764 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q767 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q327) 1 RankCircuits.Cash.Proof.eps
     let q768 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q767
     have q769 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q766 (@RankCircuits.Cash.Proof.azr ℝ q6 q768)
     have q770 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q762 q763 q329 q765 q769
     have q771 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q770)
     have q772 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3891200, 0⟩) (⟨0, 3891200, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q767) (@Eq.refl Bool true)
     have q773 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 3891200, 0⟩) (⟨7782400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q764) (@Eq.refl Bool true)
     let q774 := RankCircuits.Cash.Proof.leaf ⟨0, 3891200, 0⟩ q767
     let q775 := RankCircuits.Cash.Proof.leaf ⟨7782400, 0, 0⟩ q764
     have q776 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q772 q773 (@RankCircuits.Cash.Proof.aj ℝ q6 q774 q775)
     have q777 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q31
     let q778 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q31) 1 RankCircuits.Cash.Proof.eps
     have q779 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q778 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q780 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q778 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q781 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q525
     have q782 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q780 (@RankCircuits.Cash.Proof.azr ℝ q6 q781)
     have q783 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q777 q524 q29 q779 q782
     have q784 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q783)
     have q785 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q771 q776) q784 (@RankCircuits.Cash.Proof.right0 ℝ _ q781 _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q774 q775 q781 _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ q774 q781) (@RankCircuits.Cash.Proof.aj ℝ _ _ q775)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q786 := RankCircuits.Cash.Proof.node q774 q781
     let q787 := RankCircuits.Cash.Proof.node q760 q786
     have q788 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q760 q786) (@RankCircuits.Cash.Proof.aj ℝ q6 q787 q775)
     let q789 := RankCircuits.Cash.Proof.node q787 q775
     have q790 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q788 (@RankCircuits.Cash.Proof.aj ℝ q6 q759 q789)
     let q791 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q778
     have q792 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q759 q789) q791
     have q793 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q790 q792
     have q794 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q756 q761) q785 q793
     have q795 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q283 q477 q149
     have q796 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q2))
     have q797 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q467 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q798 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q273 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q799 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Real.log q11) q282 q274 q279 q798
     have q800 := @RankCircuits.Cash.Proof.normSub ℝ _ (-Real.log q2) (Real.log q11) q468 q274 (RankCircuits.Cash.Proof.node q274 q468) (RankCircuits.Cash.Proof.normNeg _ _ _ q473 q797) q799 (@RankCircuits.Cash.Proof.ajs ℝ q6 q468 q274)
     have q801 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q800 q796
     have q802 := RankCircuits.Cash.L.negD _ _ 4 q795 (RankCircuits.Cash.L.packD _ _ q801)
     have q803 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q282 q476) RankCircuits.Cash.Proof.Kind.eq q802
     have q804 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000, 0, 0⟩) (⟨2000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q273) rfl
     have q805 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000, 0, 0⟩) (⟨2000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q467) rfl
     let q806 := RankCircuits.Cash.Proof.leaf ⟨2000, 0, 0⟩ q273
     let q807 := RankCircuits.Cash.Proof.leaf ⟨2000, 0, 0⟩ q467
     have q808 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q804 q805 (@RankCircuits.Cash.Proof.aj ℝ q6 q806 q807)
     let q810 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q39) 1 RankCircuits.Cash.Proof.eps
     let q811 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q59) 1 RankCircuits.Cash.Proof.eps
     let q812 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q811
     let q813 := RankCircuits.Cash.Proof.node q596 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q810) q812)
     have q814 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q59
     have q815 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q39
     have q816 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q595 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q817 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q811 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q818 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q810
     have q819 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q817 (@RankCircuits.Cash.Proof.azr ℝ q6 q818)
     have q820 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q816 q819 (@RankCircuits.Cash.Proof.azl ℝ q6 q818)
     have q821 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q591 q814 q815 q41 (@RankCircuits.Cash.Proof.aj ℝ q6 q596 q812) q820
     have q822 := @RankCircuits.Cash.L.weaken ℝ _ q39 1 3 rfl (RankCircuits.Cash.L.refute _ _ q107)
     have q823 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q595 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q824 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q810 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q825 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q811 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q826 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q824 q825 q149
     have q827 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q823 q826 q149
     have q829 := fun (q809 : RankCircuits.Cash.L.D q813 3) => RankCircuits.Cash.L.orClash _ _ _ _ q821 q822 (RankCircuits.Cash.L.negD _ _ _ q827 q809)
     have q830 := @RankCircuits.Cash.L.unpackD ℝ q6 q813 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q829)
     have q831 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q595) rfl
     have q832 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q810) rfl
     have q833 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q811) rfl
     have q834 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q832 q833 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q835 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q595
     let q836 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q810
     let q837 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q811
     have q838 := @RankCircuits.Cash.Proof.aj ℝ q6 q835 (RankCircuits.Cash.Proof.node q836 q837)
     have q839 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q831 q834 q838
     let q840 := RankCircuits.Cash.Proof.node q806 q836
     have q841 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q806 q836) (@RankCircuits.Cash.Proof.aj ℝ q6 q840 q837)
     let q842 := RankCircuits.Cash.Proof.node q840 q837
     have q843 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q841 (@RankCircuits.Cash.Proof.aj ℝ q6 q835 q842)
     have q844 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q835 q842) q807
     have q845 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q843 q844
     have q846 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q803 q808) (RankCircuits.Cash.Proof.heqMul _ _ _ q830 q839) q845
     let q848 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q569 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q217)) q312
     have q849 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q568 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q850 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q217
     have q851 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q849 (@RankCircuits.Cash.Proof.azl ℝ q6 q850)
     have q852 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q851 q313 (@RankCircuits.Cash.Proof.azr ℝ q6 q850)
     have q853 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q564 q254 q214 q347 (@RankCircuits.Cash.Proof.aj ℝ q6 q569 q312) q852
     have q854 := @RankCircuits.Cash.L.weaken ℝ _ q213 1 3 rfl (RankCircuits.Cash.L.refute _ _ q376)
     have q855 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q257 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q856 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q568 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q857 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q217 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q858 := @RankCircuits.Cash.Proof.both ℝ _ q569 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q217) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q568) q850 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q856 q857 q149
     have q859 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q858 q855 q149
     have q861 := fun (q847 : RankCircuits.Cash.L.D q848 3) => RankCircuits.Cash.L.orClash _ _ _ _ q853 q854 (RankCircuits.Cash.L.negD _ _ _ q859 q847)
     have q862 := @RankCircuits.Cash.L.unpackD ℝ q6 q848 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q861)
     have q863 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨124518400, 0, 0⟩) (⟨124518400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q257) rfl
     have q864 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨124518400, 0, 0⟩) (⟨124518400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q568) rfl
     have q865 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨124518400, 0, 0⟩) (⟨0, 124518400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q217) rfl
     let q866 := RankCircuits.Cash.Proof.leaf ⟨124518400, 0, 0⟩ q568
     let q867 := RankCircuits.Cash.Proof.leaf ⟨0, 124518400, 0⟩ q217
     have q868 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q864 q865 (@RankCircuits.Cash.Proof.aj ℝ q6 q866 q867)
     let q869 := RankCircuits.Cash.Proof.leaf ⟨124518400, 0, 0⟩ q257
     have q870 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q866 q867) q869
     have q871 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q868 q863 q870
     let q872 := RankCircuits.Cash.Proof.node q840 q867
     have q873 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q840 q867) (@RankCircuits.Cash.Proof.aj ℝ q6 q872 q837)
     let q874 := RankCircuits.Cash.Proof.node q866 q835
     let q875 := RankCircuits.Cash.Proof.node q872 q837
     have q876 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q835 q866) q873 (@RankCircuits.Cash.Proof.aj ℝ q6 q874 q875)
     have q877 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q874 q875) (RankCircuits.Cash.Proof.node q869 q807)
     have q878 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q876 (@RankCircuits.Cash.Proof.ajs ℝ q6 q807 q869) q877
     have q879 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q846 (RankCircuits.Cash.Proof.heqMul _ _ _ q862 q871) q878
     let q880 := RankCircuits.Cash.Proof.node q787 q872
     let q881 := RankCircuits.Cash.Proof.node q837 q775
     have q882 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q787 q872) (@RankCircuits.Cash.Proof.ajs ℝ q6 q775 q837) (@RankCircuits.Cash.Proof.aj ℝ q6 q880 q881)
     let q883 := RankCircuits.Cash.Proof.node q759 q874
     let q884 := RankCircuits.Cash.Proof.node q880 q881
     have q885 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q759 q874) q882 (@RankCircuits.Cash.Proof.aj ℝ q6 q883 q884)
     let q886 := RankCircuits.Cash.Proof.node q791 q869
     have q887 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q791 q869) (@RankCircuits.Cash.Proof.aj ℝ q6 q886 q807)
     have q888 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q883 q884) (RankCircuits.Cash.Proof.node q886 q807)
     have q889 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q885 q887 q888
     have q890 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q794 q879 q889
     have q891 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 32490356819713668938964, 17856⟩ RankCircuits.Cash.Proof.eps) q883
     let q892 := RankCircuits.Cash.Proof.node q715 (RankCircuits.Cash.Proof.leaf ⟨46873676698379800000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     let q893 := RankCircuits.Cash.Proof.node q892 q880
     have q894 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q892 q880) (@RankCircuits.Cash.Proof.aj ℝ q6 q893 q881)
     let q895 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 32490356819713668938964, 17856⟩ RankCircuits.Cash.Proof.eps) q883
     let q896 := RankCircuits.Cash.Proof.node q893 q881
     have q897 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q891 q894 (@RankCircuits.Cash.Proof.aj ℝ q6 q895 q896)
     let q898 := RankCircuits.Cash.Proof.node q807 q716
     have q899 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q716 q807) (@RankCircuits.Cash.Proof.aj ℝ q6 q886 q898)
     let q900 := RankCircuits.Cash.Proof.node q886 q898
     have q901 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q895 q896) q900
     have q902 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q897 q899 q901
     have q903 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q737 q890 q902
     have q904 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q335
     have q905 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q627 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q906 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q627 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q907 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q335) 1 RankCircuits.Cash.Proof.eps
     let q908 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q907
     have q909 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q906 (@RankCircuits.Cash.Proof.azl ℝ q6 q908)
     have q910 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q632 q904 q337 q905 q909
     have q911 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q907 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q912 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q906 q911 q149
     have q913 := RankCircuits.Cash.L.negD _ _ 4 q912 (RankCircuits.Cash.L.packD _ _ q910)
     have q914 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q627) rfl
     have q915 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q907) rfl
     let q916 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q907
     have q917 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q914 q915 (@RankCircuits.Cash.Proof.aj ℝ q6 q628 q916)
     have q918 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q738 q917 q913
     have q919 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q628 q916) RankCircuits.Cash.Proof.Kind.eq q918
     have q920 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31129600, 0, 0⟩) (⟨31129600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q627) rfl
     have q921 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨31129600, 0, 0⟩) (⟨0, 15564800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q907) rfl
     let q922 := RankCircuits.Cash.Proof.leaf ⟨31129600, 0, 0⟩ q627
     let q923 := RankCircuits.Cash.Proof.leaf ⟨0, 15564800, 0⟩ q907
     have q924 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q920 q921 (@RankCircuits.Cash.Proof.aj ℝ q6 q922 q923)
     let q925 := RankCircuits.Cash.Proof.node q835 q922
     have q926 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q835 q922) (@RankCircuits.Cash.Proof.aj ℝ q6 q866 q925)
     let q927 := RankCircuits.Cash.Proof.node q866 q925
     have q928 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q926 (@RankCircuits.Cash.Proof.aj ℝ q6 q759 q927)
     let q929 := RankCircuits.Cash.Proof.node q759 q927
     have q930 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 32490356819713668938964, 17856⟩ RankCircuits.Cash.Proof.eps) q929
     have q931 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q928 q930
     let q932 := RankCircuits.Cash.Proof.node q893 q923
     have q933 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q893 q923) (@RankCircuits.Cash.Proof.aj ℝ q6 q932 q881)
     let q934 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 32490356819713668938964, 17856⟩ RankCircuits.Cash.Proof.eps) q929
     let q935 := RankCircuits.Cash.Proof.node q932 q881
     have q936 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q931 q933 (@RankCircuits.Cash.Proof.aj ℝ q6 q934 q935)
     have q937 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q934 q935) q900
     have q938 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q936 q937
     have q939 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q903 (RankCircuits.Cash.Proof.heqMul _ _ _ q919 q924) q938
     have q940 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 25 25 q23) rfl
     let q941 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 25 RankCircuits.Cash.Proof.eps)
     have q942 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q941
     let q943 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 50 RankCircuits.Cash.Proof.eps)
     have q944 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q943
     let q945 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q941) 1 RankCircuits.Cash.Proof.eps
     have q946 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q945 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q947 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q945 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q948 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q943) 1 RankCircuits.Cash.Proof.eps
     let q949 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q948
     have q950 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q947 (@RankCircuits.Cash.Proof.azr ℝ q6 q949)
     have q951 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q942 q944 q940 q946 q950
     have q952 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q951)
     have q953 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q948) (@Eq.refl Bool true)
     have q954 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q945) (@Eq.refl Bool true)
     let q955 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q948
     let q956 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q945
     have q957 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q953 q954 (@RankCircuits.Cash.Proof.aj ℝ q6 q955 q956)
     have q958 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q467 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q959 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q467 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q960 := @RankCircuits.Cash.Proof.left1 ℝ _ q475 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q467) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q467) RankCircuits.Cash.Proof.z q475 q959 (@RankCircuits.Cash.Proof.azr ℝ q6 q475)
     have q961 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q474 q470 q484 q958 q960
     have q962 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q961)
     have q963 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q466) rfl
     have q964 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q467) rfl
     let q965 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q466
     let q966 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q467
     have q967 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q963 q964 (@RankCircuits.Cash.Proof.aj ℝ q6 q965 q966)
     have q968 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q271 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q969 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q271 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q970 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q271) q812 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q271) RankCircuits.Cash.Proof.z q812 q969 (@RankCircuits.Cash.Proof.azl ℝ q6 q812)
     have q971 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q278 q814 q60 q968 q970
     have q972 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q969 q825 q149
     have q973 := RankCircuits.Cash.L.negD _ _ 4 q972 (RankCircuits.Cash.L.packD _ _ q971)
     have q974 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q271) rfl
     have q975 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q811) rfl
     let q976 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q811
     have q977 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q974 q975 (@RankCircuits.Cash.Proof.aj ℝ q6 q272 q976)
     have q978 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q738 q977 q973
     have q979 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q272 q976) RankCircuits.Cash.Proof.Kind.eq q978
     have q980 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 400, 0⟩) (⟨0, 400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q271) rfl
     have q981 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 400, 0⟩) (⟨200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q811) rfl
     let q982 := RankCircuits.Cash.Proof.leaf ⟨0, 400, 0⟩ q271
     let q983 := RankCircuits.Cash.Proof.leaf ⟨200, 0, 0⟩ q811
     have q984 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q980 q981 (@RankCircuits.Cash.Proof.aj ℝ q6 q982 q983)
     have q985 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q962 q967) (RankCircuits.Cash.Proof.heqMul _ _ _ q979 q984) (@RankCircuits.Cash.Proof.left0 ℝ _ q965 q966 _ _ _
       (@RankCircuits.Cash.Proof.right1 ℝ _ q982 q983 q965 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q965 q983) (@RankCircuits.Cash.Proof.aj ℝ _ q982 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q966))
     have q986 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q907 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q987 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q907 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q988 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q764)
     have q989 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q987 q988
     have q990 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q904 q762 q333 q986 q989
     have q991 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q764 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q992 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q907) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q764) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q907) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q764) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q987 q991 q149
     have q993 := RankCircuits.Cash.L.negD _ _ 4 q992 (RankCircuits.Cash.L.packD _ _ q990)
     have q994 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q907) rfl
     have q995 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q764) rfl
     let q996 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q764
     have q997 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q994 q995 (@RankCircuits.Cash.Proof.aj ℝ q6 q908 q996)
     have q998 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q738 q997 q993
     have q999 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q908 q996) RankCircuits.Cash.Proof.Kind.eq q998
     have q1000 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨15564800, 0, 0⟩) (⟨15564800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q907) rfl
     have q1001 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨15564800, 0, 0⟩) (⟨0, 7782400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q764) rfl
     let q1002 := RankCircuits.Cash.Proof.leaf ⟨15564800, 0, 0⟩ q907
     let q1003 := RankCircuits.Cash.Proof.leaf ⟨0, 7782400, 0⟩ q764
     have q1004 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1000 q1001 (@RankCircuits.Cash.Proof.aj ℝ q6 q1002 q1003)
     let q1005 := RankCircuits.Cash.Proof.node q965 q983
     let q1006 := RankCircuits.Cash.Proof.node q1005 q1003
     have q1007 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1005 q1003) (@RankCircuits.Cash.Proof.aj ℝ q6 q1002 q1006)
     let q1008 := RankCircuits.Cash.Proof.node q1002 q1006
     have q1009 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1007 (@RankCircuits.Cash.Proof.aj ℝ q6 q982 q1008)
     have q1010 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q982 q1008) q966
     have q1011 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1009 q1010
     have q1012 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q985 (RankCircuits.Cash.Proof.heqMul _ _ _ q999 q1004) q1011
     let q1013 := RankCircuits.Cash.Proof.node q955 q1006
     have q1014 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q955 q1006) (@RankCircuits.Cash.Proof.aj ℝ q6 q1002 q1013)
     let q1015 := RankCircuits.Cash.Proof.node q1002 q1013
     have q1016 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1014 (@RankCircuits.Cash.Proof.aj ℝ q6 q982 q1015)
     have q1017 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q982 q1015) (RankCircuits.Cash.Proof.node q956 q966)
     have q1018 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1016 (@RankCircuits.Cash.Proof.aj ℝ q6 q956 q966) q1017
     have q1019 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q952 q957) q1012 q1018
     have q1020 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q767 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1021 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q767 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1022 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q513)
     have q1023 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1021 q1022
     have q1024 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q763 q512 q325 q1020 q1023
     have q1025 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q513 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1026 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q767) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q513) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q767) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q513) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1021 q1025 q149
     have q1027 := RankCircuits.Cash.L.negD _ _ 4 q1026 (RankCircuits.Cash.L.packD _ _ q1024)
     have q1028 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q767) rfl
     have q1029 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q513) rfl
     let q1030 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q513
     have q1031 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1028 q1029 (@RankCircuits.Cash.Proof.aj ℝ q6 q768 q1030)
     have q1032 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q738 q1031 q1027
     have q1033 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q768 q1030) RankCircuits.Cash.Proof.Kind.eq q1032
     have q1034 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3891200, 0, 0⟩) (⟨3891200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q767) rfl
     have q1035 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨3891200, 0, 0⟩) (⟨0, 1945600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q513) rfl
     let q1036 := RankCircuits.Cash.Proof.leaf ⟨3891200, 0, 0⟩ q767
     let q1037 := RankCircuits.Cash.Proof.leaf ⟨0, 1945600, 0⟩ q513
     have q1038 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1034 q1035 (@RankCircuits.Cash.Proof.aj ℝ q6 q1036 q1037)
     have q1039 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q53
     let q1040 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q53) 1 RankCircuits.Cash.Proof.eps
     have q1041 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1040 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1042 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1040 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1043 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q607)
     have q1044 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1042 q1043
     have q1045 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1039 q606 q51 q1041 q1044
     have q1046 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1045)
     have q1047 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q607) rfl
     have q1048 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1040) (@Eq.refl Bool true)
     let q1049 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q607
     let q1050 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q1040
     have q1051 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1047 q1048 (@RankCircuits.Cash.Proof.aj ℝ q6 q1049 q1050)
     have q1052 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1033 q1038) (RankCircuits.Cash.Proof.heqMul _ _ _ q1046 q1051) (@RankCircuits.Cash.Proof.right0 ℝ _ q1049 q1050 _ _ _
       (@RankCircuits.Cash.Proof.left1 ℝ _ q1036 q1037 q1049 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1037 q1049) (@RankCircuits.Cash.Proof.aj ℝ _ q1036 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1050))
     have q1053 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q68
     let q1054 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q68) 1 RankCircuits.Cash.Proof.eps
     have q1055 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1054 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1056 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1054 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1057 := @RankCircuits.Cash.Proof.left1 ℝ _ q281 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1054) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1054) RankCircuits.Cash.Proof.z q281 q1056 (@RankCircuits.Cash.Proof.azr ℝ q6 q281)
     have q1058 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1053 q277 q66 q1055 q1057
     have q1059 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1058)
     have q1060 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨400, 0, 0⟩) (⟨400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q275) rfl
     have q1061 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨400, 0, 0⟩) (⟨0, 800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1054) (@Eq.refl Bool true)
     let q1062 := RankCircuits.Cash.Proof.leaf ⟨400, 0, 0⟩ q275
     let q1063 := RankCircuits.Cash.Proof.leaf ⟨0, 800, 0⟩ q1054
     have q1064 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1060 q1061 (@RankCircuits.Cash.Proof.aj ℝ q6 q1062 q1063)
     have q1065 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1052 (RankCircuits.Cash.Proof.heqMul _ _ _ q1059 q1064) (@RankCircuits.Cash.Proof.both ℝ _ _ q1050 q1062 q1063 _ _ _
       (@RankCircuits.Cash.Proof.left1 ℝ _ q1036 _ q1062 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1062) (@RankCircuits.Cash.Proof.aj ℝ _ q1036 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1050 q1063) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q1068 := fun (q1066 : RankCircuits.Cash.L.D q160 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q152 q18 q154 q158 _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q115) (@RankCircuits.Cash.L.topD ℝ q6 q8) q151 q1066 rfl
     have q1069 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1070 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1069 q155 q149
     have q1071 := RankCircuits.Cash.L.negD _ _ _ q1070 (RankCircuits.Cash.L.refute _ _ q1068)
     let q1072 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q156
     have q1073 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1072 q10) RankCircuits.Cash.Proof.Kind.ge q1071
     have q1074 := RankCircuits.Cash.Proof.preB q210 _ _ _ 31250 31250 q23
     have q1075 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1074 rfl
     have q1076 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 31250 RankCircuits.Cash.Proof.eps))
     have q1077 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 62500 RankCircuits.Cash.Proof.eps))
     let q1078 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 31250 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
     have q1079 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1078 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1080 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1078 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1081 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 62500 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
     let q1082 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1081
     have q1083 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1080 (@RankCircuits.Cash.Proof.azr ℝ q6 q1082)
     have q1084 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1076 q1077 q1075 q1079 q1083
     have q1085 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1084)
     have q1086 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 30400, 0⟩) (⟨0, 30400, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1081) (@Eq.refl Bool true)
     have q1087 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 30400, 0⟩) (⟨60800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1078) (@Eq.refl Bool true)
     let q1088 := RankCircuits.Cash.Proof.leaf ⟨0, 30400, 0⟩ q1081
     let q1089 := RankCircuits.Cash.Proof.leaf ⟨60800, 0, 0⟩ q1078
     have q1090 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1086 q1087 (@RankCircuits.Cash.Proof.aj ℝ q6 q1088 q1089)
     have q1091 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q1073 (RankCircuits.Cash.Proof.heqMul _ _ _ q1085 q1090) (@RankCircuits.Cash.Proof.right0 ℝ _ q1088 q1089 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q1072 q10 q1088 _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ q10 q1088) (@RankCircuits.Cash.Proof.aj ℝ _ q1072 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1089))
     let q1092 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1037 q1049) q1062
     let q1093 := RankCircuits.Cash.Proof.node q10 q1088
     let q1094 := RankCircuits.Cash.Proof.node q1092 q1093
     have q1095 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1092 q1093) (@RankCircuits.Cash.Proof.aj ℝ q6 q1036 q1094)
     let q1096 := RankCircuits.Cash.Proof.node q1036 q1094
     have q1097 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1095 (@RankCircuits.Cash.Proof.aj ℝ q6 q1072 q1096)
     let q1098 := RankCircuits.Cash.Proof.node q1050 q1063
     have q1099 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1072 q1096) (RankCircuits.Cash.Proof.node q1089 q1098)
     have q1100 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1097 (@RankCircuits.Cash.Proof.ajs ℝ q6 q1098 q1089) q1099
     have q1101 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q1065 q1091 q1100
     let q1102 := RankCircuits.Cash.Proof.node q1036 q1002
     let q1103 := RankCircuits.Cash.Proof.node q1013 q1094
     have q1104 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q1002 q1036) (@RankCircuits.Cash.Proof.aj ℝ q6 q1013 q1094) (@RankCircuits.Cash.Proof.aj ℝ q6 q1102 q1103)
     let q1105 := RankCircuits.Cash.Proof.node q982 q1072
     let q1106 := RankCircuits.Cash.Proof.node q1102 q1103
     have q1107 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q982 q1072) q1104 (@RankCircuits.Cash.Proof.aj ℝ q6 q1105 q1106)
     let q1108 := RankCircuits.Cash.Proof.node q1050 q966
     have q1109 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q966 q1050) (@RankCircuits.Cash.Proof.aj ℝ q6 q1108 q1063)
     let q1110 := RankCircuits.Cash.Proof.node q1089 q956
     let q1111 := RankCircuits.Cash.Proof.node q1108 q1063
     have q1112 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q956 q1089) q1109 (@RankCircuits.Cash.Proof.aj ℝ q6 q1110 q1111)
     have q1113 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1105 q1106) (RankCircuits.Cash.Proof.node q1110 q1111)
     have q1114 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1107 q1112 q1113
     have q1115 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q1019 q1101 q1114
     let q1116 := RankCircuits.Cash.Proof.node q759 q1072
     have q1117 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q759 q1072) (@RankCircuits.Cash.Proof.aj ℝ q6 q982 q1116)
     let q1118 := RankCircuits.Cash.Proof.node q982 q1116
     have q1119 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1117 (@RankCircuits.Cash.Proof.aj ℝ q6 q1118 q927)
     have q1120 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 32490356819713668938964, 17856⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q1118 q927)
     have q1121 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1119 q1120
     have q1122 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q767 (⟨0, 3891200, 0⟩) (⟨3891200, 0, 0⟩) rfl
     have q1123 := @RankCircuits.Cash.Proof.left0 ℝ _ q774 q781 q1036 RankCircuits.Cash.Proof.z q781 q1122 (@RankCircuits.Cash.Proof.azl ℝ q6 q781)
     let q1124 := RankCircuits.Cash.Proof.node q760 q781
     have q1125 := @RankCircuits.Cash.Proof.left1 ℝ _ q760 q786 q1036 q781 q1124 q1123 (@RankCircuits.Cash.Proof.aj ℝ q6 q760 q781)
     have q1126 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1125 (@RankCircuits.Cash.Proof.aj ℝ q6 q1124 q872)
     have q1127 := @RankCircuits.Cash.Proof.aj ℝ q6 q892 (RankCircuits.Cash.Proof.node q1124 q872)
     have q1128 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1126 q1127
     have q1129 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q907 (⟨0, 15564800, 0⟩) (⟨15564800, 0, 0⟩) rfl
     have q1130 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1128 q1129 (@RankCircuits.Cash.Proof.azr ℝ _ _)
     have q1131 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q764 (⟨7782400, 0, 0⟩) (⟨0, 7782400, 0⟩) rfl
     have q1132 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q811 (⟨0, 8, 0⟩) (⟨200, 0, 0⟩) (⟨192, 0, 0⟩) rfl
     let q1133 := RankCircuits.Cash.Proof.leaf ⟨192, 0, 0⟩ q811
     have q1134 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1132 (@RankCircuits.Cash.Proof.aj ℝ q6 q965 q1133)
     let q1135 := RankCircuits.Cash.Proof.node q965 q1133
     have q1136 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1134 q1131 (@RankCircuits.Cash.Proof.azr ℝ q6 q1135)
     have q1137 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1136 (@RankCircuits.Cash.Proof.aj ℝ q6 q955 q1135)
     have q1138 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q955 q1135) q1094
     have q1139 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1137 q1138
     have q1140 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1130 q1139 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q1141 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1121 q1140 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q1142 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q467 (⟨2000, 0, 0⟩) (⟨0, 64, 0⟩) (⟨1936, 0, 0⟩) rfl
     let q1143 := RankCircuits.Cash.Proof.leaf ⟨1936, 0, 0⟩ q467
     have q1144 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1142 (@RankCircuits.Cash.Proof.aj ℝ q6 q1050 q1143)
     let q1145 := RankCircuits.Cash.Proof.node q1050 q1143
     let q1146 := RankCircuits.Cash.Proof.node q716 q1063
     have q1147 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1144 (@RankCircuits.Cash.Proof.aj ℝ q6 q716 q1063) (@RankCircuits.Cash.Proof.aj ℝ q6 q1145 q1146)
     have q1148 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1110 q886) (RankCircuits.Cash.Proof.node q1145 q1146)
     have q1149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q886 q1110) q1147 q1148
     have q1150 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1141 q1149 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q1151 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q939 q1115 q1150
     have q1152 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q271 (⟨400, 0, 0⟩) (⟨0, 400, 0⟩) rfl
     have q1153 := @RankCircuits.Cash.Proof.left1 ℝ _ q267 q298 q982 RankCircuits.Cash.Proof.z q267 q1152 (@RankCircuits.Cash.Proof.azr ℝ q6 q267)
     have q1154 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q463 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
     have q1155 := @RankCircuits.Cash.Proof.left1 ℝ _ q447 q496 q759 RankCircuits.Cash.Proof.z q447 q1154 (@RankCircuits.Cash.Proof.azr ℝ q6 q447)
     have q1156 := @RankCircuits.Cash.Proof.both ℝ _ q680 q157 q759 q1072 q447 RankCircuits.Cash.Proof.z q447 q1155 q1069 (@RankCircuits.Cash.Proof.azr ℝ q6 q447)
     let q1157 := RankCircuits.Cash.Proof.node q267 q447
     have q1158 := @RankCircuits.Cash.Proof.both ℝ _ q546 q682 q982 q1116 q267 q447 q1157 q1153 q1156 (@RankCircuits.Cash.Proof.aj ℝ q6 q267 q447)
     have q1159 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q568 (⟨0, 124518400, 0⟩) (⟨124518400, 0, 0⟩) rfl
     have q1160 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q595 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
     have q1161 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q627 (⟨0, 31129600, 0⟩) (⟨31129600, 0, 0⟩) rfl
     have q1162 := @RankCircuits.Cash.Proof.both ℝ _ q602 q646 q835 q922 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1160 q1161 q149
     have q1163 := @RankCircuits.Cash.Proof.both ℝ _ q575 q654 q866 q925 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1159 q1162 q149
     have q1164 := @RankCircuits.Cash.Proof.both ℝ _ q684 q657 q1118 q927 q1157 RankCircuits.Cash.Proof.z q1157 q1158 q1163 (@RankCircuits.Cash.Proof.azr ℝ q6 q1157)
     have q1165 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨32490356819713668938964, 0, 17856⟩) (⟨0, 32490356819713668938964, 17856⟩) rfl
     have q1166 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨32490356819713668938964, 0, 17856⟩ RankCircuits.Cash.Proof.eps) q227 (RankCircuits.Cash.Proof.leaf
       ⟨0, 32490356819713668938964, 17856⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q227 q1165 (@RankCircuits.Cash.Proof.azl ℝ q6 q227)
     have q1167 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨32490356819713668938964, 0, 17856⟩ RankCircuits.Cash.Proof.eps) q227) q247 (RankCircuits.Cash.Proof.leaf
       ⟨0, 32490356819713668938964, 17856⟩ RankCircuits.Cash.Proof.eps) q227 (RankCircuits.Cash.Proof.node q227 q247) q1166 (@RankCircuits.Cash.Proof.aj ℝ q6 q227 q247)
     have q1168 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q227 q247) q1157
     have q1169 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1167 q1164 q1168
     have q1170 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q525 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q1171 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q525
     have q1172 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1170 (@RankCircuits.Cash.Proof.aj ℝ q6 q760 q1171)
     have q1173 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q217 (⟨124518400, 0, 0⟩) (⟨0, 124518400, 0⟩) rfl
     have q1174 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q273 (⟨0, 400, 0⟩) (⟨2000, 0, 0⟩) (⟨1600, 0, 0⟩) rfl
     let q1175 := RankCircuits.Cash.Proof.leaf ⟨1600, 0, 0⟩ q273
     have q1176 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1174 (@RankCircuits.Cash.Proof.aj ℝ q6 q1175 q836)
     let q1177 := RankCircuits.Cash.Proof.node q1175 q836
     have q1178 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1176 q1173 (@RankCircuits.Cash.Proof.azr ℝ q6 q1177)
     let q1179 := RankCircuits.Cash.Proof.node q760 q1171
     have q1180 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1172 q1178 (@RankCircuits.Cash.Proof.aj ℝ q6 q1179 q1177)
     have q1181 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
       (⟨0, 46873676022135600000000, 17856⟩) (⟨46873676698379800000000, 0, 17856⟩) (⟨676244200000000, 0, 17856⟩) rfl
     have q1182 := @RankCircuits.Cash.Proof.aj ℝ q6 q715 (RankCircuits.Cash.Proof.leaf ⟨676244200000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q1183 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1181 q1182
     have q1184 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q715 (RankCircuits.Cash.Proof.leaf ⟨676244200000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node q1179 q1177)
     have q1185 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1183 q1180 q1184
     have q1186 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q513 (⟨1945600, 0, 0⟩) (⟨0, 1945600, 0⟩) rfl
     have q1187 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q607 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
     have q1188 := @RankCircuits.Cash.Proof.both ℝ _ q521 q616 q1037 q1049 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1186 q1187 q149
     have q1189 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q275 (⟨0, 400, 0⟩) (⟨400, 0, 0⟩) rfl
     have q1190 := @RankCircuits.Cash.Proof.both ℝ _ q659 q296 (RankCircuits.Cash.Proof.node q1037 q1049) q1062 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1188 q1189 q149
     have q1191 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1190 (@RankCircuits.Cash.Proof.azl ℝ q6 q1093)
     have q1192 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q466 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
     have q1193 := @RankCircuits.Cash.Proof.right0 ℝ _ q965 q1133 q497 RankCircuits.Cash.Proof.z q1133 q1192 (@RankCircuits.Cash.Proof.azl ℝ q6 q1133)
     have q1194 := @RankCircuits.Cash.Proof.right1 ℝ _ q955 q1135 q497 q1133 (RankCircuits.Cash.Proof.node q955 q1133) q1193 (@RankCircuits.Cash.Proof.aj ℝ q6 q955 q1133)
     have q1195 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q955 q1133) q1093
     have q1196 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1194 q1191 q1195
     have q1197 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1185 q1196 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q1198 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1169 q1197 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q1199 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q257 (⟨1028371200, 0, 0⟩) (⟨124518400, 0, 0⟩) (⟨1152889600, 0, 0⟩) rfl
     let q1200 := RankCircuits.Cash.Proof.leaf ⟨1152889600, 0, 0⟩ q257
     have q1201 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1199 (@RankCircuits.Cash.Proof.aj ℝ q6 q588 q1200)
     let q1202 := RankCircuits.Cash.Proof.node q588 q1200
     have q1203 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1201 (@RankCircuits.Cash.Proof.aj ℝ q6 q791 q1202)
     let q1204 := RankCircuits.Cash.Proof.node q791 q1202
     have q1205 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1203 (@RankCircuits.Cash.Proof.aj ℝ q6 q1110 q1204)
     have q1206 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q467 (⟨0, 32, 0⟩) (⟨1936, 0, 0⟩) (⟨1904, 0, 0⟩) rfl
     let q1207 := RankCircuits.Cash.Proof.leaf ⟨1904, 0, 0⟩ q467
     have q1208 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1206 (@RankCircuits.Cash.Proof.aj ℝ q6 q1050 q1207)
     let q1209 := RankCircuits.Cash.Proof.node q1050 q1207
     let q1210 := RankCircuits.Cash.Proof.node q1146 q669
     have q1211 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1208 (@RankCircuits.Cash.Proof.ajs ℝ q6 q669 q1146) (@RankCircuits.Cash.Proof.aj ℝ q6 q1209 q1210)
     have q1212 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1110 q1204) (RankCircuits.Cash.Proof.node q1209 q1210)
     have q1213 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1205 q1211 q1212
     have q1214 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1198 q1213 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q1215 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q699 q1151 q1214
     have q1216 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 248775⟩) rfl
     have q1217 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q1218 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl
     have q1219 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨15625, 0, 0⟩) rfl
     have q1220 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q1221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q1220 rfl
     have q1222 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q1223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q1222 (@Eq.refl Bool true)
     have q1224 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩)
       (⟨248776, 0, 0⟩) rfl
     have q1225 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q1226 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1224 q1225
     have q1227 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q194 q1217 q1218 q1219 q1221 q1223 q1226 (@Eq.refl Bool true)
     have q1228 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨17857, 0, 0⟩)
       (⟨0, 17857, 0⟩) rfl
     have q1229 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1224 q1228 q149
     have q1230 := RankCircuits.Cash.L.negD _ _ 1 q1229 (RankCircuits.Cash.L.packD _ _ q1227)
     have q1231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q200 rfl
     have q1232 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     have q1233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q1232 (@Eq.refl Bool true)
     have q1234 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q1235 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1231 q1233 q1234
     have q1236 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q1216 q1235 q1230
     have q1237 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 17857, 248775⟩)
       (⟨17857, 0, 248775⟩) rfl
     have q1238 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q723 q1237 q149
     have q1239 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q1238 q1236)
     have q1240 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨472674400000000, 0, 17856⟩) rfl
     have q1241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨472674400000000, 0, 17856⟩) (⟨0, 472674400000000, 17856⟩) q200 rfl
     have q1242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨472674400000000, 0, 17856⟩) (⟨1900000000, 0, 0⟩) q1232 rfl
     have q1243 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 472674400000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1900000000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q1244 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1241 q1242 q1243
     have q1245 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1239 q1240 q1244
     have q1246 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q35
     have q1247 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q810 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1248 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q810 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1249 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q35) 1 RankCircuits.Cash.Proof.eps
     let q1250 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1249
     have q1251 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1248 (@RankCircuits.Cash.Proof.azl ℝ q6 q1250)
     have q1252 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q815 q1246 q37 q1247 q1251
     have q1253 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1249 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1254 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1248 q1253 q149
     have q1255 := RankCircuits.Cash.L.negD _ _ 4 q1254 (RankCircuits.Cash.L.packD _ _ q1252)
     have q1256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q810) rfl
     have q1257 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1249) rfl
     have q1258 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1256 q1257 (@RankCircuits.Cash.Proof.aj ℝ _ q818 _)
     have q1259 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q738 q1258 q1255
     have q1260 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q818 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1249)) RankCircuits.Cash.Proof.Kind.eq q1259
     have q1261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q810) rfl
     have q1262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1249) rfl
     have q1263 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1261 q1262 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q1264 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1245 (RankCircuits.Cash.Proof.heqMul _ _ _ q1260 q1263) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q1265 := RankCircuits.Cash.Proof.preB q210 _ _ _ 15625 15625 q23
     have q1266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1265 rfl
     have q1267 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q409 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1268 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q409 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1269 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1078)
     have q1270 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1268 q1269
     have q1271 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q415 q1076 q1266 q1267 q1270
     have q1272 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1078 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1273 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q409) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1078) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q409) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q1078) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1268 q1272 q149
     have q1274 := RankCircuits.Cash.L.negD _ _ 4 q1273 (RankCircuits.Cash.L.packD _ _ q1271)
     have q1275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q409) rfl
     have q1276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1078) rfl
     let q1277 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1078
     have q1278 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1275 q1276 (@RankCircuits.Cash.Proof.aj ℝ q6 q410 q1277)
     have q1279 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q738 q1278 q1274
     have q1280 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q410 q1277) RankCircuits.Cash.Proof.Kind.eq q1279
     have q1281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨121600, 0, 0⟩) (⟨121600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q409) rfl
     have q1282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨121600, 0, 0⟩) (⟨0, 60800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1078) rfl
     let q1283 := RankCircuits.Cash.Proof.leaf ⟨121600, 0, 0⟩ q409
     let q1284 := RankCircuits.Cash.Proof.leaf ⟨0, 60800, 0⟩ q1078
     have q1285 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1281 q1282 (@RankCircuits.Cash.Proof.aj ℝ q6 q1283 q1284)
     let q1287 := RankCircuits.Cash.Proof.node q709 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q945) q476)
     have q1288 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 24 1 q23) rfl
     have q1289 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q708 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q1290 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q945
     have q1291 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q477 (@RankCircuits.Cash.Proof.azr ℝ q6 q1290)
     have q1292 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1289 q1291 (@RankCircuits.Cash.Proof.azl ℝ q6 q1290)
     have q1293 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q704 q474 q942 q1288 (@RankCircuits.Cash.Proof.aj ℝ q6 q709 q476) q1292
     have q1297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 6 q23) rfl
     have q1300 := fun (q1298 : RankCircuits.Cash.L.D q741 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q739 _ _ _ (RankCircuits.Cash.L.refute _ _ q488) (RankCircuits.Cash.L.refute _ _ q488) q1298 rfl
     have q1302 := fun (q1296 : RankCircuits.Cash.L.D q701 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1297 _ _ _ (RankCircuits.Cash.L.refute _ _ q1300) (RankCircuits.Cash.L.refute _ _ q1300) q1296 rfl
     have q1304 := fun (q1295 : RankCircuits.Cash.L.D q703 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q700 _ _ _ (RankCircuits.Cash.L.refute _ _ q1302) (RankCircuits.Cash.L.refute _ _ q1302) q1295 rfl
     have q1306 := fun (q1294 : RankCircuits.Cash.L.D q941 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1288 _ 1 _ (RankCircuits.Cash.L.refute _ _ q1304) (RankCircuits.Cash.L.packD _ _ q83) q1294 rfl
     have q1307 := @RankCircuits.Cash.L.weaken ℝ _ q941 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1306)
     have q1308 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q708 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1309 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q945 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1310 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q945) q476 q1290 q468 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1309 q797 q149
     have q1311 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1308 q1310 q149
     have q1313 := fun (q1286 : RankCircuits.Cash.L.D q1287 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1293 q1307 (RankCircuits.Cash.L.negD _ _ _ q1311 q1286)
     have q1314 := @RankCircuits.Cash.L.unpackD ℝ q6 q1287 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1313)
     have q1315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q708) rfl
     have q1316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q945) rfl
     have q1317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q467) rfl
     let q1318 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q945
     let q1319 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q467
     have q1320 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1316 q1317 (@RankCircuits.Cash.Proof.aj ℝ q6 q1318 q1319)
     let q1321 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q708
     have q1322 := @RankCircuits.Cash.Proof.aj ℝ q6 q1321 (RankCircuits.Cash.Proof.node q1318 q1319)
     have q1323 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1315 q1320 q1322
     have q1324 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1280 q1285) (RankCircuits.Cash.Proof.heqMul _ _ _ q1314 q1323) (@RankCircuits.Cash.Proof.both ℝ _ q1283 q1284 q1321 _ _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ q1283 q1321) (@RankCircuits.Cash.Proof.right0 ℝ _ q1318 q1319 q1284 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1284 q1318) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1319)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q1325 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 472674400000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1321
     let q1326 := RankCircuits.Cash.Proof.node q1321 (RankCircuits.Cash.Proof.leaf ⟨0, 472674400000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     let q1327 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q810
     have q1328 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1325 (@RankCircuits.Cash.Proof.aj ℝ q6 q1326 q1327)
     let q1329 := RankCircuits.Cash.Proof.node q1326 q1327
     have q1330 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1328 (@RankCircuits.Cash.Proof.aj ℝ q6 q1283 q1329)
     let q1331 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1900000000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q1249)
     let q1332 := RankCircuits.Cash.Proof.node q1284 q1318
     let q1333 := RankCircuits.Cash.Proof.node q1331 q1332
     have q1334 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1331 q1332) (@RankCircuits.Cash.Proof.aj ℝ q6 q1333 q1319)
     have q1335 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1283 q1329) (RankCircuits.Cash.Proof.node q1333 q1319)
     have q1336 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1330 q1334 q1335
     have q1337 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1264 q1324 q1336
     have q1338 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1249 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1339 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1249 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1340 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q778)
     have q1341 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1339 q1340
     have q1342 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1246 q777 q33 q1338 q1341
     have q1343 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q778 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1344 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1249) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q778) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1249) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q778) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1339 q1343 q149
     have q1345 := RankCircuits.Cash.L.negD _ _ 4 q1344 (RankCircuits.Cash.L.packD _ _ q1342)
     have q1346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1249) rfl
     have q1347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q778) (@Eq.refl Bool true)
     let q1348 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q778
     have q1349 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1346 q1347 (@RankCircuits.Cash.Proof.aj ℝ q6 q1250 q1348)
     have q1350 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q738 q1349 q1345
     have q1351 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1250 q1348) RankCircuits.Cash.Proof.Kind.eq q1350
     have q1352 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1249) rfl
     have q1353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q778) rfl
     let q1354 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q1249
     let q1355 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q778
     have q1356 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1352 q1353 (@RankCircuits.Cash.Proof.aj ℝ q6 q1354 q1355)
     have q1357 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q3))
     have q1358 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Real.log q3)
     let q1359 := RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps
     have q1360 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1359 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1361 := RankCircuits.Cash.Proof.normNeg _ _ _ q1358 q1360
     have q1362 := @RankCircuits.Cash.Proof.normAtom ℝ q6 (Real.log q3⁻¹)
     let q1363 := RankCircuits.Cash.Proof.pre (Real.log q3⁻¹) 1 RankCircuits.Cash.Proof.eps
     have q1364 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1363 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1365 := RankCircuits.Cash.Proof.normNeg _ _ _ q1362 q1364
     let q1366 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1359
     let q1367 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1363
     have q1368 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1361 q1365 (@RankCircuits.Cash.Proof.ajs ℝ q6 q1366 q1367)
     have q1369 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q1368 q1357
     have q1370 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1363 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1371 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1359 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q1372 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1363
     let q1373 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1359
     have q1374 := @RankCircuits.Cash.Proof.both ℝ _ q1367 q1366 q1372 q1373 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1370 q1371 q149
     have q1375 := RankCircuits.Cash.L.negD _ _ 4 q1374 (RankCircuits.Cash.L.packD _ _ q1369)
     have q1376 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1372 q1373) RankCircuits.Cash.Proof.Kind.eq q1375
     have q1377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1363) (@Eq.refl Bool true)
     have q1378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1359) rfl
     have q1379 := @RankCircuits.Cash.Proof.mulL ℝ _ q1372 q1373 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q1367 q1366 (RankCircuits.Cash.Proof.node q1367 q1366) q1377 q1378
       (@RankCircuits.Cash.Proof.aj ℝ q6 q1367 q1366)
     have q1380 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q358
     have q1381 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q355
     let q1382 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q358) 1 RankCircuits.Cash.Proof.eps
     have q1383 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1382 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1384 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1382 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1385 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q355) 1 RankCircuits.Cash.Proof.eps
     let q1386 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1385
     have q1387 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1384 (@RankCircuits.Cash.Proof.azr ℝ q6 q1386)
     have q1388 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1380 q1381 q356 q1383 q1387
     have q1389 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1388)
     have q1390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 249036800, 0⟩) (⟨0, 249036800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1385) (@Eq.refl Bool true)
     have q1391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 249036800, 0⟩) (⟨498073600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1382) (@Eq.refl Bool true)
     let q1392 := RankCircuits.Cash.Proof.leaf ⟨0, 249036800, 0⟩ q1385
     let q1393 := RankCircuits.Cash.Proof.leaf ⟨498073600, 0, 0⟩ q1382
     have q1394 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1390 q1391 (@RankCircuits.Cash.Proof.aj ℝ q6 q1392 q1393)
     have q1395 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1376 q1379) (RankCircuits.Cash.Proof.heqMul _ _ _ q1389 q1394) (@RankCircuits.Cash.Proof.right0 ℝ _ q1392 q1393 _ _ _
       (@RankCircuits.Cash.Proof.left0 ℝ _ q1367 q1366 q1392 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1367 q1392) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1366)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1393))
     let q1396 := RankCircuits.Cash.Proof.node q1367 q1392
     let q1397 := RankCircuits.Cash.Proof.node q1355 q1396
     have q1398 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1355 q1396) (@RankCircuits.Cash.Proof.aj ℝ q6 q1397 q1366)
     let q1399 := RankCircuits.Cash.Proof.node q1397 q1366
     have q1400 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1398 (@RankCircuits.Cash.Proof.aj ℝ q6 q1354 q1399)
     have q1401 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1354 q1399) q1393
     have q1402 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1400 q1401
     have q1403 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1351 q1356) q1395 q1402
     have q1404 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q240 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1405 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q240 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1406 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q579)
     have q1407 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1405 q1406
     have q1408 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q236 q578 q430 q1404 q1407
     have q1409 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q579 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1410 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q240) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q579) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q240) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q579) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1405 q1409 q149
     have q1411 := RankCircuits.Cash.L.negD _ _ 4 q1410 (RankCircuits.Cash.L.packD _ _ q1408)
     have q1412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q240) rfl
     have q1413 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q579) rfl
     let q1414 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q579
     have q1415 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1412 q1413 (@RankCircuits.Cash.Proof.aj ℝ q6 q241 q1414)
     have q1416 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q738 q1415 q1411
     have q1417 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q241 q1414) RankCircuits.Cash.Proof.Kind.eq q1416
     have q1418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨486400, 0, 0⟩) (⟨486400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q240) rfl
     have q1419 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨486400, 0, 0⟩) (⟨0, 243200, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q579) rfl
     let q1420 := RankCircuits.Cash.Proof.leaf ⟨486400, 0, 0⟩ q240
     let q1421 := RankCircuits.Cash.Proof.leaf ⟨0, 243200, 0⟩ q579
     have q1422 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1418 q1419 (@RankCircuits.Cash.Proof.aj ℝ q6 q1420 q1421)
     have q1423 := RankCircuits.Cash.Proof.preB q210 _ _ _ 125000 125000 q23
     have q1424 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1423 rfl
     let q1425 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 125000 RankCircuits.Cash.Proof.eps)
     have q1426 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1425
     let q1427 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 250000 RankCircuits.Cash.Proof.eps)
     have q1428 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1427
     let q1429 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1425) 1 RankCircuits.Cash.Proof.eps
     have q1430 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1429 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1431 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1429 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1432 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1427) 1 RankCircuits.Cash.Proof.eps
     let q1433 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1432
     have q1434 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1431 (@RankCircuits.Cash.Proof.azr ℝ q6 q1433)
     have q1435 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1426 q1428 q1424 q1430 q1434
     have q1436 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1435)
     have q1437 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7600, 0⟩) (⟨0, 7600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1432) (@Eq.refl Bool true)
     have q1438 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 7600, 0⟩) (⟨15200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1429) (@Eq.refl Bool true)
     let q1439 := RankCircuits.Cash.Proof.leaf ⟨0, 7600, 0⟩ q1432
     let q1440 := RankCircuits.Cash.Proof.leaf ⟨15200, 0, 0⟩ q1429
     have q1441 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1437 q1438 (@RankCircuits.Cash.Proof.aj ℝ q6 q1439 q1440)
     have q1442 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1417 q1422) (RankCircuits.Cash.Proof.heqMul _ _ _ q1436 q1441) (@RankCircuits.Cash.Proof.left1 ℝ _ q1420 q1421 _ _ _
       (@RankCircuits.Cash.Proof.right0 ℝ _ q1439 q1440 q1421 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1421 q1439) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1440)) (@RankCircuits.Cash.Proof.aj ℝ _ q1420 _))
     have q1444 := @RankCircuits.Cash.L.linkOne ℝ q6 RankCircuits.Cash.L.Rules.realLaw
     have q1445 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl
     have q1446 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q23 rfl
     have q1447 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
       (⟨6, 0, 0⟩) rfl
     have q1448 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl
     have q1449 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q23 rfl
     have q1450 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨3, 0, 0⟩) rfl
     have q1451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q23 rfl
     have q1452 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
       (⟨2, 0, 0⟩) rfl
     have q1453 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q194 q194 q1218 q1218 q1451 q1452
     have q1454 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q1453 q194 q1448 q1218 q1449 q1450
     have q1455 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q1454 q1454 q1445 q1445 q1446 q1447
     have q1456 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl
     have q1457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q23 rfl
     have q1458 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q1455 q1217 q1456 q1219 q1457 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q1459 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999⟩) rfl
     have q1460 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl
     have q1461 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
     have q1462 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
     have q1463 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1464 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1462 q1463 q149
     have q1465 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q1444 q1458 q1459 q1460 q1461 q1464
     have q1466 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
     have q1467 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q253 (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q253 q1466 (@RankCircuits.Cash.Proof.azl ℝ q6 q253)
     have q1468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q23 rfl
     have q1469 := @RankCircuits.Cash.L.topD ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q1470 := RankCircuits.Cash.L.posScaleD _ _ _ _ q1459 q1468 q1469
     have q1471 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
     have q1472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q23 rfl
     have q1473 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 1000000) q1472
     have q1474 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q1473 q1468
     have q1475 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 1 1000000) q1474
     have q1476 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q252 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1477 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q210) q1476
     have q1478 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q252)
     have q1479 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1475 q1477 q1478
     have q1480 := And.left (And.right (And.right (And.right (eps_small e))))
     have q1481 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1479 q1480
     have q1482 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q252) rfl
     have q1483 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1461 q1482 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q1484 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q1460 q1483 (RankCircuits.Cash.L.packD _ _ q1481)
     have q1485 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q252 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have q1486 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q729 q1485 q149
     have q1487 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q23 rfl
     have q1488 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q252) rfl
     have q1489 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q253
     have q1490 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1487 q1488 q1489
     have q1491 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q1459 q1490 (RankCircuits.Cash.L.negD _ _ _ q1486 q1484)
     have q1492 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨6, 0, 0⟩) rfl
     have q1493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q200 rfl
     have q1494 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q257) rfl
     have q1495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) q1232 rfl
     have q1496 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q312
     have q1497 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1495 q1494 q1496
     have q1498 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q312)
     have q1499 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1493 q1497 q1498
     have q1501 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
     have q1502 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1503 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1502 (@RankCircuits.Cash.Proof.azl ℝ q6 q312)
     have q1504 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1501 q1503 (@RankCircuits.Cash.Proof.azl ℝ q6 q312)
     have q1506 := fun (q1443 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q257))) 1) => have q1500 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q1492 q1499 q1443 :);
       (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q254 q1465 q1467 q1504 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q364) q1470 q1491 q1500 (@Eq.refl Bool true) :)
     have q1507 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q257 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
     have q1508 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
     have q1509 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1508 q1507 q149
     have q1510 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q723 q1509 q149
     have q1511 := RankCircuits.Cash.L.negD _ _ _ q1510 (RankCircuits.Cash.L.refute _ _ q1506)
     have q1512 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q257))) RankCircuits.Cash.Proof.Kind.ge q1511
     have q1513 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨11400000000, 0, 0⟩) rfl
     have q1514 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11400000000, 0, 0⟩) (⟨0, 11400000000, 0⟩) q200 rfl
     have q1515 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨11400000000, 0, 0⟩) (⟨0, 1900000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q257) rfl
     have q1516 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨11400000000, 0, 0⟩) (⟨0, 1900000000, 0⟩) q1232 rfl
     let q1517 := RankCircuits.Cash.Proof.leaf ⟨0, 1900000000, 0⟩ q257
     have q1518 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1900000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1517
     have q1519 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1516 q1515 q1518
     have q1520 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 11400000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1900000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1517)
     have q1521 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1514 q1519 q1520
     have q1522 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1512 q1513 q1521
     have q1523 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q2 2 q465 _ q462 (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 1 _ q465 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _
       (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2)) q484) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q472) q739
     have q1524 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1523 q1297
     have q1525 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1524 q700
     have q1526 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1525 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q1288
     have q1527 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1526 q940
     have q1528 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 50 50 q23) rfl
     have q1529 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1527 q1528
     have q1530 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q948 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1531 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q948 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1532 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q948
     have q1533 := @RankCircuits.Cash.Proof.left0 ℝ _ q1532 q1373 q955 RankCircuits.Cash.Proof.z q1373 q1531 (@RankCircuits.Cash.Proof.azl ℝ q6 q1373)
     have q1534 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q944 (RankCircuits.Cash.L.linkGiven _ _ _ q1529 q1358) q1528 q1530 q1533
     have q1535 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1531 q1360 q149
     have q1536 := RankCircuits.Cash.L.negD _ _ 4 q1535 (RankCircuits.Cash.L.packD _ _ q1534)
     have q1537 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q948) rfl
     have q1538 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1359) rfl
     let q1539 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1359
     have q1540 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1537 q1538 (@RankCircuits.Cash.Proof.aj ℝ q6 q949 q1539)
     have q1541 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q738 q1540 q1536
     have q1542 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q949 q1539) RankCircuits.Cash.Proof.Kind.eq q1541
     have q1543 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q948) rfl
     have q1544 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1359) rfl
     have q1545 := @RankCircuits.Cash.Proof.mulL ℝ _ q949 q1539 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q1532 q1373 (RankCircuits.Cash.Proof.node q1532 q1373) q1543 q1544
       (@RankCircuits.Cash.Proof.aj ℝ q6 q1532 q1373)
     have q1546 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q1522 (RankCircuits.Cash.Proof.heqMul _ _ _ q1542 q1545) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1532 q1373 _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q1532) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q1517 q1373 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1517 q1373) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q1547 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 11400000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1532
     let q1548 := RankCircuits.Cash.Proof.node q1421 q1439
     let q1549 := RankCircuits.Cash.Proof.node q1517 q1373
     let q1550 := RankCircuits.Cash.Proof.node q1548 q1549
     have q1551 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1900000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1550
     have q1552 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1548 q1549) q1551
     let q1553 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1900000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1550
     have q1554 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1552 (@RankCircuits.Cash.Proof.aj ℝ q6 q1553 q1440)
     let q1555 := RankCircuits.Cash.Proof.node q1420 q1547
     have q1556 := @RankCircuits.Cash.Proof.aj ℝ q6 q1555 (RankCircuits.Cash.Proof.node q1553 q1440)
     have q1557 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1420 q1547) q1554 q1556
     have q1558 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q1442 q1546 q1557
     have q1559 := @RankCircuits.Cash.Proof.right1 ℝ _ q1517 q1373 q1366 RankCircuits.Cash.Proof.z q1517 q1371 (@RankCircuits.Cash.Proof.azr ℝ q6 q1517)
     let q1560 := RankCircuits.Cash.Proof.node q1548 q1517
     have q1561 := @RankCircuits.Cash.Proof.right1 ℝ _ q1548 q1549 q1366 q1517 q1560 q1559 (@RankCircuits.Cash.Proof.aj ℝ q6 q1548 q1517)
     have q1562 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1561 (@RankCircuits.Cash.Proof.aj ℝ q6 q1397 q1560)
     have q1563 := @RankCircuits.Cash.Proof.ajs ℝ q6 q1354 (RankCircuits.Cash.Proof.leaf ⟨0, 1900000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     let q1564 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1900000000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1354
     let q1565 := RankCircuits.Cash.Proof.node q1397 q1560
     have q1566 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1563 q1562 (@RankCircuits.Cash.Proof.aj ℝ q6 q1564 q1565)
     let q1567 := RankCircuits.Cash.Proof.node q1564 q1565
     let q1568 := RankCircuits.Cash.Proof.node q1393 q1440
     have q1569 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1566 (@RankCircuits.Cash.Proof.aj ℝ q6 q1393 q1440) (@RankCircuits.Cash.Proof.aj ℝ q6 q1567 q1568)
     have q1570 := @RankCircuits.Cash.Proof.aj ℝ q6 q1555 (RankCircuits.Cash.Proof.node q1567 q1568)
     have q1571 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1569 q1570
     have q1572 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q1403 q1558 q1571
     have q1573 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 472674400000000, 17856⟩)
       (⟨0, 11400000000, 0⟩) (⟨0, 676244200000000, 17856⟩) rfl
     have q1574 := @RankCircuits.Cash.Proof.aj ℝ q6 q1321 (RankCircuits.Cash.Proof.leaf ⟨0, 676244200000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q1575 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1573 q1574
     let q1576 := RankCircuits.Cash.Proof.node q1321 (RankCircuits.Cash.Proof.leaf ⟨0, 676244200000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
     have q1577 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1575 (@RankCircuits.Cash.Proof.aj ℝ q6 q1576 q1327)
     let q1578 := RankCircuits.Cash.Proof.node q1576 q1327
     have q1579 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1577 (@RankCircuits.Cash.Proof.aj ℝ q6 q1578 q1532)
     have q1580 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1420 q1283) (RankCircuits.Cash.Proof.node q1578 q1532)
     have q1581 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q1283 q1420) q1579 q1580
     have q1582 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1249 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q1583 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1900000000, 0, 0⟩)
       (⟨0, 1900000000, 0⟩) rfl
     have q1584 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1583 q1582 q149
     have q1585 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1584 (@RankCircuits.Cash.Proof.azl ℝ q6 q1332)
     have q1586 := @RankCircuits.Cash.Proof.right0 ℝ _ q1564 q1565 q1333 q1332 (RankCircuits.Cash.Proof.node q1332 q1565) q1585 (@RankCircuits.Cash.Proof.aj ℝ q6 q1332 q1565)
     let q1587 := RankCircuits.Cash.Proof.node q1393 q1319
     have q1588 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q1319 q1393) (@RankCircuits.Cash.Proof.aj ℝ q6 q1587 q1440)
     have q1589 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1332 q1565) (RankCircuits.Cash.Proof.node q1587 q1440)
     have q1590 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1586 q1588 q1589
     have q1591 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1581 q1590 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q1592 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1337 q1572 q1591
     let q1594 := RankCircuits.Cash.Proof.node q261 (RankCircuits.Cash.Proof.node q312 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1382))
     have q1595 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q260 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1596 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1382)
     have q1597 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q313 q1596
     have q1598 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1595 q1597 q1596
     have q1599 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q256 q254 q1380 q359 (@RankCircuits.Cash.Proof.aj ℝ q6 q261 q312) q1598
     have q1600 := @RankCircuits.Cash.L.weaken ℝ _ q358 1 3 rfl (RankCircuits.Cash.L.refute _ _ q368)
     have q1601 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q260 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1602 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1382 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1603 := @RankCircuits.Cash.Proof.both ℝ _ q312 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1382) q306 (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ q1382) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q855 q1602 q149
     have q1604 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1601 q1603 q149
     have q1606 := fun (q1593 : RankCircuits.Cash.L.D q1594 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1599 q1600 (RankCircuits.Cash.L.negD _ _ _ q1604 q1593)
     have q1607 := @RankCircuits.Cash.L.unpackD ℝ q6 q1594 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1606)
     have q1608 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨498073600, 0, 0⟩) (⟨498073600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q260) rfl
     have q1609 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨498073600, 0, 0⟩) (⟨498073600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q257) rfl
     have q1610 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨498073600, 0, 0⟩) (⟨0, 498073600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1382) rfl
     let q1611 := RankCircuits.Cash.Proof.leaf ⟨498073600, 0, 0⟩ q257
     let q1612 := RankCircuits.Cash.Proof.leaf ⟨0, 498073600, 0⟩ q1382
     have q1613 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1609 q1610 (@RankCircuits.Cash.Proof.aj ℝ q6 q1611 q1612)
     let q1614 := RankCircuits.Cash.Proof.leaf ⟨498073600, 0, 0⟩ q260
     have q1615 := @RankCircuits.Cash.Proof.aj ℝ q6 q1614 (RankCircuits.Cash.Proof.node q1611 q1612)
     have q1616 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1608 q1613 q1615
     have q1617 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q56
     have q1618 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q811 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1619 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q811 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1620 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q56) 1 RankCircuits.Cash.Proof.eps
     let q1621 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1620
     have q1622 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1619 (@RankCircuits.Cash.Proof.azl ℝ q6 q1621)
     have q1623 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q814 q1617 q57 q1618 q1622
     have q1624 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1620 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1625 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1619 q1624 q149
     have q1626 := RankCircuits.Cash.L.negD _ _ 4 q1625 (RankCircuits.Cash.L.packD _ _ q1623)
     have q1627 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q811) rfl
     have q1628 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1620) rfl
     have q1629 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1627 q1628 (@RankCircuits.Cash.Proof.aj ℝ _ q812 _)
     have q1630 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q738 q1629 q1626
     have q1631 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q812 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1620)) RankCircuits.Cash.Proof.Kind.eq q1630
     have q1632 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q811) rfl
     have q1633 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1620) rfl
     have q1634 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1632 q1633 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let q1636 := RankCircuits.Cash.Proof.node q781 (RankCircuits.Cash.Proof.node q1372 q16)
     have q1637 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q3 q3 _ _ q1529 q1529 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4)) q1362
     have q1638 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q525 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1639 := @RankCircuits.Cash.Proof.left0 ℝ _ q1367 q191 q1372 RankCircuits.Cash.Proof.z q191 q1370 (@RankCircuits.Cash.Proof.azl ℝ q6 q191)
     have q1640 := @RankCircuits.Cash.Proof.both ℝ _ q1171 (RankCircuits.Cash.Proof.node q1367 q191) q781 q1372 RankCircuits.Cash.Proof.z q191 q191 q1638 q1639 (@RankCircuits.Cash.Proof.azl ℝ q6 q191)
     have q1641 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q524 q1637 q17 q176 (@RankCircuits.Cash.Proof.aj ℝ q6 q781 q1372) q1640
     have q1644 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q6 q3)
     let q1650 := RankCircuits.Cash.Proof.pre q2 100 RankCircuits.Cash.Proof.eps
     have q1651 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1650 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1652 := RankCircuits.Cash.Proof.normNeg _ _ _ q1529 q1651
     have q1653 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1650)
     have q1654 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q1652 q1653
     have q1659 := fun (q1657 : RankCircuits.Cash.L.D q943 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q940 _ _ _ (RankCircuits.Cash.L.refute _ _ q1306) (RankCircuits.Cash.L.refute _ _ q1306) q1657 rfl
     have q1661 := fun (q1656 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1650) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q1528 _ _ _ (RankCircuits.Cash.L.refute _ _ q1659)
       (RankCircuits.Cash.L.refute _ _ q1659) q1656 rfl
     have q1662 := RankCircuits.Cash.L.negD _ _ _ q1651 (RankCircuits.Cash.L.refute _ _ q1661)
     have q1664 := fun (q1649 : q3 ≤ 0) => have q1655 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1654 q1649 :); have q1663 := (RankCircuits.Cash.L.intersect _ 5 2
       (RankCircuits.Cash.L.packD _ _ q1655) q1662 :); (RankCircuits.Cash.L.botD _ q1663 :)
     have q1665 := fun (q1643 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12) 6) => have q1648 := (fun (q1645 : 0 < q3⁻¹) => have q1646 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _
       (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q3 q3 _ _ q1529 q1529 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (@RankCircuits.Cash.Proof.normZero ℝ q6) q149) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q1645 :); have q1647 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q1646) q1643 :);
       (RankCircuits.Cash.L.botD _ q1647 :) :); (Or.elim (And.left (And.right q1644)) q1648 q1664 :)
     have q1667 := fun (q1642 : RankCircuits.Cash.L.D q14 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q176 _ _ _ (RankCircuits.Cash.L.refute _ _ q113) (RankCircuits.Cash.L.refute _ _ q1665) q1642 rfl
     have q1668 := @RankCircuits.Cash.L.weaken ℝ _ q14 1 3 rfl (RankCircuits.Cash.L.refute _ _ q1667)
     have q1670 := fun (q1635 : RankCircuits.Cash.L.D q1636 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1641 q1668 (@RankCircuits.Cash.L.negD ℝ _ q1636 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ q781 _ q1171 _ _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q525 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.both ℝ _ q1372 q16 q1367 q191 _ _ _ q1364 q188 q149) q149) q1635)
     have q1671 := @RankCircuits.Cash.L.unpackD ℝ q6 q1636 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1670)
     let q1673 := RankCircuits.Cash.Proof.node q812 (RankCircuits.Cash.Proof.node q1621 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1040))
     have q1674 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1620 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1675 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1040)
     have q1676 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1674 q1675
     have q1677 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q817 q1676 q1675
     have q1678 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1617 q814 q1039 q54 (@RankCircuits.Cash.Proof.ajs ℝ q6 q1621 q812) q1677
     have q1679 := @RankCircuits.Cash.L.weaken ℝ _ q53 1 3 rfl (RankCircuits.Cash.L.refute _ _ q99)
     have q1680 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1040 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1681 := @RankCircuits.Cash.Proof.both ℝ _ q1621 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1040) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1620) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ q1040) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1624 q1680 q149
     have q1682 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q825 q1681 q149
     have q1684 := fun (q1672 : RankCircuits.Cash.L.D q1673 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1678 q1679 (RankCircuits.Cash.L.negD _ _ _ q1682 q1672)
     have q1685 := @RankCircuits.Cash.L.unpackD ℝ q6 q1673 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1684)
     have q1686 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q811) rfl
     have q1687 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1620) rfl
     have q1688 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1040) rfl
     let q1689 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q1620
     let q1690 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q1040
     have q1691 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1687 q1688 (@RankCircuits.Cash.Proof.aj ℝ q6 q1689 q1690)
     let q1692 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q811
     have q1693 := @RankCircuits.Cash.Proof.aj ℝ q6 q1692 (RankCircuits.Cash.Proof.node q1689 q1690)
     have q1694 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1686 q1691 q1693
     let q1695 := RankCircuits.Cash.Proof.node q16 q1690
     have q1696 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q16 q1690) (@RankCircuits.Cash.Proof.aj ℝ q6 q1689 q1695)
     let q1697 := RankCircuits.Cash.Proof.node q1689 q1695
     have q1698 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1696 (@RankCircuits.Cash.Proof.aj ℝ q6 q1372 q1697)
     have q1699 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q781 q1692) (RankCircuits.Cash.Proof.node q1372 q1697)
     have q1700 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q781 q1692) q1698 q1699
     have q1701 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q1671 (RankCircuits.Cash.Proof.heqMul _ _ _ q1685 q1694) q1700
     have q1702 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q811 (⟨0, 128, 0⟩) (⟨0, 64, 0⟩) (⟨0, 192, 0⟩) rfl
     let q1703 := RankCircuits.Cash.Proof.leaf ⟨0, 192, 0⟩ q811
     have q1704 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1702 (@RankCircuits.Cash.Proof.aj ℝ q6 q781 q1703)
     have q1705 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1620 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
     have q1706 := @RankCircuits.Cash.Proof.right0 ℝ _ q1689 q1695 (RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q1620) RankCircuits.Cash.Proof.z q1695 q1705 (@RankCircuits.Cash.Proof.azl ℝ q6 q1695)
     have q1707 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1706 (@RankCircuits.Cash.Proof.aj ℝ q6 q1372 q1695)
     let q1708 := RankCircuits.Cash.Proof.node q781 q1703
     have q1709 := @RankCircuits.Cash.Proof.aj ℝ q6 q1708 (RankCircuits.Cash.Proof.node q1372 q1695)
     have q1710 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1704 q1707 q1709
     have q1711 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1631 q1634) q1701 q1710
     have q1712 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1607 q1616) q1711 (@RankCircuits.Cash.Proof.both ℝ _ q1614 _ q1708 _ _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ q1614 q1708) (@RankCircuits.Cash.Proof.both ℝ _ q1611 q1612 q1372 q1695 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q1611 q1372) (@RankCircuits.Cash.Proof.aj ℝ _ q1612 q1695)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q1714 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 1000000 RankCircuits.Cash.Proof.eps)
     let q1715 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1714) 1 RankCircuits.Cash.Proof.eps
     have q1716 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1714
     have q1717 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q210)
     have q1718 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1717 q251
     have q1719 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1718 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q210) q359
     have q1720 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1719 q356
     have q1721 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1720 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q210) q353
     have q1722 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1721 q350
     have q1723 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1722 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q210) q347
     have q1724 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1723 q212
     have q1725 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1724 q344
     have q1726 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1725 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q210) q340
     have q1727 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1726 q337
     have q1728 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1727 q333
     have q1729 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1728 q329
     have q1730 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1729 q325
     have q1731 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1730 q321
     have q1732 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1731 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q210) q310
     have q1733 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1732 q232
     have q1734 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1733 q430
     have q1735 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1734 q426
     have q1736 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1735 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q210) q417
     have q1737 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1736 q1266
     have q1738 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1737 q1075
     have q1739 := RankCircuits.Cash.Proof.preB q210 _ _ _ 62500 62500 q23
     have q1740 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1739 rfl
     have q1741 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1738 q1740
     have q1742 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1741 q1424
     have q1743 := RankCircuits.Cash.Proof.preB q210 _ _ _ 250000 250000 q23
     have q1744 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1743 rfl
     have q1745 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1742 q1744
     have q1746 := RankCircuits.Cash.Proof.preB q210 _ _ _ 500000 500000 q23
     have q1747 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1746 rfl
     have q1748 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1745 q1747
     have q1749 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1748 q79 (@RankCircuits.Cash.Proof.aj ℝ _ q1714 _)
     have q1750 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q1749 (And.left (eps_small e))
     have q1751 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1752 := @RankCircuits.Cash.Proof.left1 ℝ _ q1714 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q77) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q77) RankCircuits.Cash.Proof.z q1714 q1751 (@RankCircuits.Cash.Proof.azr ℝ q6 q1714)
     let q1753 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1715
     have q1754 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q477 (@RankCircuits.Cash.Proof.azl ℝ q6 q1753)
     have q1755 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1715 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1756 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q797 q1755 q149
     have q1758 := fun (q1713 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q476 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1715)) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q1716 q474 q1752 q1754 _ 1 5 2
       (@RankCircuits.Cash.L.topD ℝ q6 q1714) (RankCircuits.Cash.L.packD _ _ q83) (RankCircuits.Cash.L.packD _ _ q1750) (RankCircuits.Cash.L.negD _ _ _ q1756 q1713) (@Eq.refl Bool true)
     have q1759 := RankCircuits.Cash.L.negD _ _ _ q1756 (RankCircuits.Cash.L.refute _ _ q1758)
     have q1760 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q468 q1753) RankCircuits.Cash.Proof.Kind.ge q1759
     have q1761 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1900, 0, 0⟩) rfl
     have q1762 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1900, 0, 0⟩) (⟨0, 1900, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q467) rfl
     have q1763 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1900, 0, 0⟩) (⟨1900, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1715) rfl
     have q1764 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1762 q1763 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q1765 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1760 q1761 q1764
     let q1766 := RankCircuits.Cash.Proof.node q1612 q1695
     let q1767 := RankCircuits.Cash.Proof.leaf ⟨0, 1900, 0⟩ q467
     let q1768 := RankCircuits.Cash.Proof.node q1766 q1767
     let q1769 := RankCircuits.Cash.Proof.leaf ⟨1900, 0, 0⟩ q1715
     have q1770 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1766 q1767) (@RankCircuits.Cash.Proof.aj ℝ q6 q1768 q1769)
     let q1771 := RankCircuits.Cash.Proof.node q1372 q1611
     let q1772 := RankCircuits.Cash.Proof.node q1768 q1769
     have q1773 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1770 (@RankCircuits.Cash.Proof.aj ℝ q6 q1771 q1772)
     have q1774 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1614 q1708) (RankCircuits.Cash.Proof.node q1771 q1772)
     have q1775 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1773 q1774
     have q1776 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q1712 q1765 q1775
     let q1777 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q210 500000 RankCircuits.Cash.Proof.eps)
     have q1778 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q1777
     let q1779 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1777) 1 RankCircuits.Cash.Proof.eps
     have q1780 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1779 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1781 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1779 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1782 := @RankCircuits.Cash.Proof.left1 ℝ _ q1753 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1779) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1779) RankCircuits.Cash.Proof.z q1753 q1781 (@RankCircuits.Cash.Proof.azr ℝ q6 q1753)
     have q1783 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1778 q1716 q1747 q1780 q1782
     have q1784 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1783)
     have q1785 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1900, 0⟩) (⟨0, 1900, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1715) rfl
     have q1786 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1900, 0⟩) (⟨3800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1779) (@Eq.refl Bool true)
     let q1787 := RankCircuits.Cash.Proof.leaf ⟨3800, 0, 0⟩ q1779
     have q1788 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1900, 0⟩ q1715) q1787
     have q1789 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1785 q1786 q1788
     have q1790 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1081 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1791 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1081 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1792 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1429)
     have q1793 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1791 q1792
     have q1794 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1077 q1426 q1740 q1790 q1793
     have q1795 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1429 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1796 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1081) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1429) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1081) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q1429) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1791 q1795 q149
     have q1797 := RankCircuits.Cash.L.negD _ _ 4 q1796 (RankCircuits.Cash.L.packD _ _ q1794)
     have q1798 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1081) rfl
     have q1799 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1429) rfl
     let q1800 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1429
     have q1801 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1798 q1799 (@RankCircuits.Cash.Proof.aj ℝ q6 q1082 q1800)
     have q1802 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q738 q1801 q1797
     have q1803 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1082 q1800) RankCircuits.Cash.Proof.Kind.eq q1802
     have q1804 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30400, 0, 0⟩) (⟨30400, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1081) rfl
     have q1805 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨30400, 0, 0⟩) (⟨0, 15200, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1429) rfl
     let q1806 := RankCircuits.Cash.Proof.leaf ⟨30400, 0, 0⟩ q1081
     let q1807 := RankCircuits.Cash.Proof.leaf ⟨0, 15200, 0⟩ q1429
     have q1808 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1804 q1805 (@RankCircuits.Cash.Proof.aj ℝ q6 q1806 q1807)
     have q1809 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1784 q1789) (RankCircuits.Cash.Proof.heqMul _ _ _ q1803 q1808) (@RankCircuits.Cash.Proof.right1 ℝ _ q1806 q1807 _ _ _
       (@RankCircuits.Cash.Proof.left0 ℝ _ _ q1787 q1807 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1807) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1787)) (@RankCircuits.Cash.Proof.aj ℝ _ q1806 _))
     have q1810 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1715 (⟨1900, 0, 0⟩) (⟨0, 1900, 0⟩) rfl
     have q1811 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1900, 0⟩ q1715) q1807 q1769 RankCircuits.Cash.Proof.z q1807 q1810 (@RankCircuits.Cash.Proof.azl ℝ q6 q1807)
     have q1812 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1811 (@RankCircuits.Cash.Proof.aj ℝ q6 q1768 q1807)
     let q1813 := RankCircuits.Cash.Proof.node q1768 q1807
     have q1814 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1812 (@RankCircuits.Cash.Proof.aj ℝ q6 q1813 q1787)
     let q1815 := RankCircuits.Cash.Proof.node q1813 q1787
     have q1816 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1814 (@RankCircuits.Cash.Proof.aj ℝ q6 q1771 q1815)
     let q1817 := RankCircuits.Cash.Proof.node q1703 q1806
     have q1818 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1703 q1806) (@RankCircuits.Cash.Proof.aj ℝ q6 q781 q1817)
     let q1819 := RankCircuits.Cash.Proof.node q781 q1817
     have q1820 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1818 (@RankCircuits.Cash.Proof.aj ℝ q6 q1614 q1819)
     have q1821 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1614 q1819) (RankCircuits.Cash.Proof.node q1771 q1815)
     have q1822 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1820 q1816 q1821
     have q1823 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1776 q1809 q1822
     have q1824 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q744 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1825 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q744 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1826 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q705)
     have q1827 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1825 q1826
     have q1828 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q742 q702 q1297 q1824 q1827
     have q1829 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q705 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1830 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q744) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q705) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q744) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q705) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1825 q1829 q149
     have q1831 := RankCircuits.Cash.L.negD _ _ 4 q1830 (RankCircuits.Cash.L.packD _ _ q1828)
     have q1832 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q744) rfl
     have q1833 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q705) rfl
     let q1834 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q705
     have q1835 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1832 q1833 (@RankCircuits.Cash.Proof.aj ℝ q6 q745 q1834)
     have q1836 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q738 q1835 q1831
     have q1837 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q745 q1834) RankCircuits.Cash.Proof.Kind.eq q1836
     have q1838 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q744) rfl
     have q1839 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q705) rfl
     let q1840 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q744
     let q1841 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q705
     have q1842 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1838 q1839 (@RankCircuits.Cash.Proof.aj ℝ q6 q1840 q1841)
     have q1843 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q273 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1844 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q273 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1845 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1054)
     have q1846 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1844 q1845
     have q1847 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q280 q1053 q69 q1843 q1846
     have q1848 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1054 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1849 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q273) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1054) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q273) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q1054) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1844 q1848 q149
     have q1850 := RankCircuits.Cash.L.negD _ _ 4 q1849 (RankCircuits.Cash.L.packD _ _ q1847)
     have q1851 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q273) rfl
     have q1852 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1054) rfl
     let q1853 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1054
     have q1854 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1851 q1852 (@RankCircuits.Cash.Proof.aj ℝ q6 q282 q1853)
     have q1855 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q738 q1854 q1850
     have q1856 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q282 q1853) RankCircuits.Cash.Proof.Kind.eq q1855
     have q1857 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1600, 0⟩) (⟨0, 1600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q273) rfl
     have q1858 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1600, 0⟩) (⟨800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1054) rfl
     let q1859 := RankCircuits.Cash.Proof.leaf ⟨0, 1600, 0⟩ q273
     let q1860 := RankCircuits.Cash.Proof.leaf ⟨800, 0, 0⟩ q1054
     have q1861 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1857 q1858 (@RankCircuits.Cash.Proof.aj ℝ q6 q1859 q1860)
     have q1862 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1837 q1842) (RankCircuits.Cash.Proof.heqMul _ _ _ q1856 q1861) (@RankCircuits.Cash.Proof.both ℝ _ q1840 q1841 q1859 q1860 _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ q1840 q1859) (@RankCircuits.Cash.Proof.aj ℝ _ q1841 q1860) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q1863 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q1432 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1864 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1432 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1865 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1779)
     have q1866 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1864 q1865
     have q1867 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1428 q1778 q1744 q1863 q1866
     have q1868 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1779 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1869 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1432) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1779) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1432) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q1779) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1864 q1868 q149
     have q1870 := RankCircuits.Cash.L.negD _ _ 4 q1869 (RankCircuits.Cash.L.packD _ _ q1867)
     have q1871 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1432) rfl
     have q1872 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1779) rfl
     let q1873 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1779
     have q1874 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1871 q1872 (@RankCircuits.Cash.Proof.aj ℝ q6 q1433 q1873)
     have q1875 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q738 q1874 q1870
     have q1876 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q1433 q1873) RankCircuits.Cash.Proof.Kind.eq q1875
     have q1877 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7600, 0, 0⟩) (⟨7600, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1432) rfl
     have q1878 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨7600, 0, 0⟩) (⟨0, 3800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1779) rfl
     let q1879 := RankCircuits.Cash.Proof.leaf ⟨7600, 0, 0⟩ q1432
     let q1880 := RankCircuits.Cash.Proof.leaf ⟨0, 3800, 0⟩ q1779
     have q1881 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1877 q1878 (@RankCircuits.Cash.Proof.aj ℝ q6 q1879 q1880)
     have q1882 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q220 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1883 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q220 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1884 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q220) q633 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q220) RankCircuits.Cash.Proof.z q633 q1883 (@RankCircuits.Cash.Proof.azl ℝ q6 q633)
     have q1885 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q216 q631 q344 q1882 q1884
     have q1886 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q629 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1887 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1883 q1886 q149
     have q1888 := RankCircuits.Cash.L.negD _ _ 4 q1887 (RankCircuits.Cash.L.packD _ _ q1885)
     have q1889 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q220) rfl
     have q1890 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q629) rfl
     let q1891 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q629
     have q1892 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1889 q1890 (@RankCircuits.Cash.Proof.aj ℝ q6 q221 q1891)
     have q1893 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q738 q1892 q1888
     have q1894 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q221 q1891) RankCircuits.Cash.Proof.Kind.eq q1893
     have q1895 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨62259200, 0, 0⟩) (⟨62259200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q220) rfl
     have q1896 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨62259200, 0, 0⟩) (⟨0, 31129600, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q629) rfl
     let q1897 := RankCircuits.Cash.Proof.leaf ⟨62259200, 0, 0⟩ q220
     let q1898 := RankCircuits.Cash.Proof.leaf ⟨0, 31129600, 0⟩ q629
     have q1899 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1895 q1896 (@RankCircuits.Cash.Proof.aj ℝ q6 q1897 q1898)
     let q1901 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q1386 q312) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q565)
     have q1902 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1385 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1903 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1385) q306 q1386 q312 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1902 q313 q149
     have q1904 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q565)
     have q1905 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1903 q1904
     have q1906 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q1381 q254 q563 q353 (@RankCircuits.Cash.Proof.aj ℝ q6 q1386 q312) q1905
     have q1907 := @RankCircuits.Cash.L.weaken ℝ _ q352 1 3 rfl (RankCircuits.Cash.L.refute _ _ q372)
     have q1908 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q565 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1909 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1385 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1910 := @RankCircuits.Cash.Proof.both ℝ _ q1386 q312 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1385) q306 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1909 q855 q149
     have q1911 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1910 q1908 q149
     have q1913 := fun (q1900 : RankCircuits.Cash.L.D q1901 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1906 q1907 (RankCircuits.Cash.L.negD _ _ _ q1911 q1900)
     have q1914 := @RankCircuits.Cash.L.unpackD ℝ q6 q1901 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1913)
     have q1915 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨249036800, 0, 0⟩) (⟨0, 249036800, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q565) rfl
     have q1916 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨249036800, 0, 0⟩) (⟨249036800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q1385) rfl
     have q1917 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨249036800, 0, 0⟩) (⟨249036800, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q257) rfl
     let q1918 := RankCircuits.Cash.Proof.leaf ⟨249036800, 0, 0⟩ q1385
     let q1919 := RankCircuits.Cash.Proof.leaf ⟨249036800, 0, 0⟩ q257
     have q1920 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1916 q1917 (@RankCircuits.Cash.Proof.aj ℝ q6 q1918 q1919)
     let q1921 := RankCircuits.Cash.Proof.leaf ⟨0, 249036800, 0⟩ q565
     have q1922 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1918 q1919) q1921
     have q1923 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1920 q1915 q1922
     have q1924 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1894 q1899) (RankCircuits.Cash.Proof.heqMul _ _ _ q1914 q1923) (@RankCircuits.Cash.Proof.left1 ℝ _ q1897 q1898 _ _ _
       (@RankCircuits.Cash.Proof.right1 ℝ _ _ q1921 q1898 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1898 q1921) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1897 _))
     let q1925 := RankCircuits.Cash.Proof.node q1879 q1919
     have q1926 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1879 q1919) (@RankCircuits.Cash.Proof.aj ℝ q6 q1918 q1925)
     let q1927 := RankCircuits.Cash.Proof.node q1898 q1921
     let q1928 := RankCircuits.Cash.Proof.node q1918 q1925
     let q1929 := RankCircuits.Cash.Proof.node q1880 q1927
     have q1930 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1926 (@RankCircuits.Cash.Proof.aj ℝ q6 q1880 q1927) (@RankCircuits.Cash.Proof.aj ℝ q6 q1928 q1929)
     have q1931 := @RankCircuits.Cash.Proof.aj ℝ q6 q1897 (RankCircuits.Cash.Proof.node q1928 q1929)
     have q1932 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1930 q1931
     have q1933 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1876 q1881) q1924 q1932
     have q1934 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1862 q1933 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1897 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1897)
       (@RankCircuits.Cash.Proof.right1 ℝ _ q1928 q1929 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1929) (@RankCircuits.Cash.Proof.aj ℝ _ q1928 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let q1935 := RankCircuits.Cash.Proof.node q1840 q781
     have q1936 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q781 q1840) (@RankCircuits.Cash.Proof.aj ℝ q6 q1935 q1859)
     let q1937 := RankCircuits.Cash.Proof.node q1935 q1859
     have q1938 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1936 (@RankCircuits.Cash.Proof.aj ℝ q6 q1937 q1817)
     have q1939 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1897 q1614) (RankCircuits.Cash.Proof.node q1937 q1817)
     have q1940 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q1614 q1897) q1938 q1939
     have q1941 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1779 (⟨3800, 0, 0⟩) (⟨0, 3800, 0⟩) rfl
     have q1942 := @RankCircuits.Cash.Proof.right0 ℝ _ q1880 q1927 q1787 RankCircuits.Cash.Proof.z q1927 q1941 (@RankCircuits.Cash.Proof.azl ℝ q6 q1927)
     let q1943 := RankCircuits.Cash.Proof.node q1841 q1860
     have q1944 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1942 (@RankCircuits.Cash.Proof.aj ℝ q6 q1943 q1927)
     let q1945 := RankCircuits.Cash.Proof.node q1943 q1927
     have q1946 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1944 (@RankCircuits.Cash.Proof.aj ℝ q6 q1813 q1945)
     have q1947 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q257 (⟨498073600, 0, 0⟩) (⟨249036800, 0, 0⟩) (⟨747110400, 0, 0⟩) rfl
     let q1948 := RankCircuits.Cash.Proof.leaf ⟨747110400, 0, 0⟩ q257
     have q1949 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1947 (@RankCircuits.Cash.Proof.aj ℝ q6 q1879 q1948)
     let q1950 := RankCircuits.Cash.Proof.node q1372 q1918
     let q1951 := RankCircuits.Cash.Proof.node q1879 q1948
     have q1952 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1372 q1918) q1949 (@RankCircuits.Cash.Proof.aj ℝ q6 q1950 q1951)
     have q1953 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1950 q1951) (RankCircuits.Cash.Proof.node q1813 q1945)
     have q1954 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1952 q1946 q1953
     have q1955 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1940 q1954 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q1956 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q1823 q1934 q1955
     let q1957 := RankCircuits.Cash.Proof.node q1859 q1327
     have q1958 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q1327 q1859) (@RankCircuits.Cash.Proof.aj ℝ q6 q1935 q1957)
     let q1959 := RankCircuits.Cash.Proof.node q1935 q1957
     have q1960 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1958 (@RankCircuits.Cash.Proof.aj ℝ q6 q1576 q1959)
     let q1961 := RankCircuits.Cash.Proof.node q1532 q1703
     have q1962 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q1532 q1703) (@RankCircuits.Cash.Proof.aj ℝ q6 q1961 q1806)
     let q1963 := RankCircuits.Cash.Proof.node q1576 q1959
     let q1964 := RankCircuits.Cash.Proof.node q1961 q1806
     have q1965 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1960 q1962 (@RankCircuits.Cash.Proof.aj ℝ q6 q1963 q1964)
     let q1966 := RankCircuits.Cash.Proof.node q1897 q1420
     let q1967 := RankCircuits.Cash.Proof.node q1614 q1283
     have q1968 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q1420 q1897) (@RankCircuits.Cash.Proof.ajs ℝ q6 q1283 q1614) (@RankCircuits.Cash.Proof.aj ℝ q6 q1966 q1967)
     have q1969 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q1966 q1967) (RankCircuits.Cash.Proof.node q1963 q1964)
     have q1970 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1968 q1965 q1969
     have q1971 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1385 (⟨0, 249036800, 0⟩) (⟨249036800, 0, 0⟩) rfl
     have q1972 := @RankCircuits.Cash.Proof.both ℝ _ q1367 q1392 q1372 q1918 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1370 q1971 q149
     have q1973 := @RankCircuits.Cash.Proof.left1 ℝ _ q1355 q1396 q1950 RankCircuits.Cash.Proof.z q1355 q1972 (@RankCircuits.Cash.Proof.azr ℝ q6 q1355)
     have q1974 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1432 (⟨0, 7600, 0⟩) (⟨7600, 0, 0⟩) rfl
     have q1975 := @RankCircuits.Cash.Proof.left1 ℝ _ q1421 q1439 q1879 RankCircuits.Cash.Proof.z q1421 q1974 (@RankCircuits.Cash.Proof.azr ℝ q6 q1421)
     have q1976 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q257 (⟨0, 1900000000, 0⟩) (⟨747110400, 0, 0⟩) (⟨0, 1152889600, 0⟩) rfl
     let q1977 := RankCircuits.Cash.Proof.leaf ⟨0, 1152889600, 0⟩ q257
     have q1978 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1975 q1976 (@RankCircuits.Cash.Proof.aj ℝ q6 q1421 q1977)
     let q1979 := RankCircuits.Cash.Proof.node q1421 q1977
     have q1980 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1973 q1978 (@RankCircuits.Cash.Proof.aj ℝ q6 q1355 q1979)
     have q1981 := @RankCircuits.Cash.Proof.aj ℝ q6 q1332 (RankCircuits.Cash.Proof.node q1355 q1979)
     have q1982 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1980 q1981
     have q1983 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1429 (⟨15200, 0, 0⟩) (⟨0, 15200, 0⟩) rfl
     have q1984 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1382 (⟨498073600, 0, 0⟩) (⟨0, 498073600, 0⟩) rfl
     have q1985 := @RankCircuits.Cash.Proof.right0 ℝ _ q1612 q1695 q1393 RankCircuits.Cash.Proof.z q1695 q1984 (@RankCircuits.Cash.Proof.azl ℝ q6 q1695)
     have q1986 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q467 (⟨0, 4, 0⟩) (⟨0, 1900, 0⟩) (⟨0, 1904, 0⟩) rfl
     let q1987 := RankCircuits.Cash.Proof.leaf ⟨0, 1904, 0⟩ q467
     have q1988 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1985 q1986 (@RankCircuits.Cash.Proof.aj ℝ q6 q1695 q1987)
     let q1989 := RankCircuits.Cash.Proof.node q1695 q1987
     have q1990 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1988 q1983 (@RankCircuits.Cash.Proof.azr ℝ q6 q1989)
     have q1991 := @RankCircuits.Cash.Proof.right0 ℝ _ q1813 q1945 (RankCircuits.Cash.Proof.node q1587 q1440) q1989 (RankCircuits.Cash.Proof.node q1989 q1945) q1990 (@RankCircuits.Cash.Proof.aj ℝ q6 q1989 q1945)
     have q1992 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1982 q1991 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q1993 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1970 q1992 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q1994 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q1592 q1956 q1993
     have q1995 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q744 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
     have q1996 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1995 q1638 q149
     have q1997 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q273 (⟨1600, 0, 0⟩) (⟨0, 1600, 0⟩) rfl
     have q1998 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q810 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
     have q1999 := @RankCircuits.Cash.Proof.both ℝ _ q1175 q836 q1859 q1327 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1997 q1998 q149
     have q2000 := @RankCircuits.Cash.Proof.both ℝ _ q1179 q1177 q1935 q1957 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1996 q1999 q149
     have q2001 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q708 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q2002 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨676244200000000, 0, 17856⟩)
       (⟨0, 676244200000000, 17856⟩) rfl
     have q2003 := @RankCircuits.Cash.Proof.both ℝ _ q715 (RankCircuits.Cash.Proof.leaf ⟨676244200000000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1321 (RankCircuits.Cash.Proof.leaf ⟨0, 676244200000000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2001 q2002 q149
     have q2004 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2003 q2000 q149
     have q2005 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q948 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q2006 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q811 (⟨192, 0, 0⟩) (⟨0, 192, 0⟩) rfl
     have q2007 := @RankCircuits.Cash.Proof.both ℝ _ q955 q1133 q1532 q1703 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2005 q2006 q149
     have q2008 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1081 (⟨0, 30400, 0⟩) (⟨30400, 0, 0⟩) rfl
     have q2009 := @RankCircuits.Cash.Proof.left1 ℝ _ q10 q1088 q1806 RankCircuits.Cash.Proof.z q10 q2008 (@RankCircuits.Cash.Proof.azr ℝ q6 q10)
     have q2010 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q955 q1133) q1093 q1961 q1806 RankCircuits.Cash.Proof.z q10 q10 q2007 q2009 (@RankCircuits.Cash.Proof.azl ℝ q6 q10)
     have q2011 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2004 q2010 (@RankCircuits.Cash.Proof.azl ℝ q6 q10)
     have q2012 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q220 (⟨0, 62259200, 0⟩) (⟨62259200, 0, 0⟩) rfl
     have q2013 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q240 (⟨0, 486400, 0⟩) (⟨486400, 0, 0⟩) rfl
     have q2014 := @RankCircuits.Cash.Proof.both ℝ _ q227 q247 q1897 q1420 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2012 q2013 q149
     have q2015 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q260 (⟨0, 498073600, 0⟩) (⟨498073600, 0, 0⟩) rfl
     have q2016 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q409 (⟨0, 121600, 0⟩) (⟨121600, 0, 0⟩) rfl
     have q2017 := @RankCircuits.Cash.Proof.both ℝ _ q267 q447 q1614 q1283 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2015 q2016 q149
     have q2018 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q227 q247) q1157 q1966 q1967 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2014 q2017 q149
     have q2019 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2018 q2011 (@RankCircuits.Cash.Proof.azl ℝ q6 q10)
     have q2020 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1078 (⟨60800, 0, 0⟩) (⟨0, 60800, 0⟩) rfl
     have q2021 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q945 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q2022 := @RankCircuits.Cash.Proof.both ℝ _ q1089 q956 q1284 q1318 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2020 q2021 q149
     have q2023 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q579 (⟨243200, 0, 0⟩) (⟨0, 243200, 0⟩) rfl
     have q2024 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q257 (⟨1152889600, 0, 0⟩) (⟨0, 1152889600, 0⟩) rfl
     have q2025 := @RankCircuits.Cash.Proof.both ℝ _ q588 q1200 q1421 q1977 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2023 q2024 q149
     have q2026 := @RankCircuits.Cash.Proof.both ℝ _ q791 q1202 q1355 q1979 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q780 q2025 q149
     have q2027 := @RankCircuits.Cash.Proof.both ℝ _ q1110 q1204 q1332 (RankCircuits.Cash.Proof.node q1355 q1979) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2022 q2026 q149
     have q2028 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1040 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
     have q2029 := @RankCircuits.Cash.Proof.right1 ℝ _ q16 q1690 q1050 RankCircuits.Cash.Proof.z q16 q2028 (@RankCircuits.Cash.Proof.azr ℝ q6 q16)
     have q2030 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q467 (⟨1904, 0, 0⟩) (⟨0, 1904, 0⟩) rfl
     have q2031 := @RankCircuits.Cash.Proof.both ℝ _ q1050 q1207 q1695 q1987 q16 RankCircuits.Cash.Proof.z q16 q2029 q2030 (@RankCircuits.Cash.Proof.azr ℝ q6 q16)
     have q2032 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q705 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
     have q2033 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q1054 (⟨0, 800, 0⟩) (⟨800, 0, 0⟩) rfl
     have q2034 := @RankCircuits.Cash.Proof.both ℝ _ q716 q1063 q1841 q1860 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2032 q2033 q149
     have q2035 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q629 (⟨31129600, 0, 0⟩) (⟨0, 31129600, 0⟩) rfl
     have q2036 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q565 (⟨249036800, 0, 0⟩) (⟨0, 249036800, 0⟩) rfl
     have q2037 := @RankCircuits.Cash.Proof.both ℝ _ q647 q576 q1898 q1921 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2035 q2036 q149
     have q2038 := @RankCircuits.Cash.Proof.both ℝ _ q1146 q669 q1943 q1927 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q2034 q2037 q149
     have q2039 := @RankCircuits.Cash.Proof.both ℝ _ q1209 q1210 q1989 q1945 q16 RankCircuits.Cash.Proof.z q16 q2031 q2038 (@RankCircuits.Cash.Proof.azr ℝ q6 q16)
     have q2040 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2027 q2039 (@RankCircuits.Cash.Proof.azl ℝ q6 q16)
     have q2041 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q2019 q2040 (@RankCircuits.Cash.Proof.aj ℝ q6 q10 q16)
     have q2042 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1215 q1994 q2041
     have q2043 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q2044 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q155 q2043 q149
     have q2046 := fun (q1 : (¬P e ^ 200 * q4 ≤ Nat.cast (l e) :)) => have q179 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q178 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q182 := (RankCircuits.Cash.L.negD _ _ 1 q181 (RankCircuits.Cash.L.packD _ _ q179) :); have q186 := (fun (q5 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q10 q16) 5) =>
       RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q17 q18 (@RankCircuits.Cash.Proof.left0 ℝ _ _ q14 q8 _ q14 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ q14))
       (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q10 _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ 1 6 (@RankCircuits.Cash.L.topD ℝ q6 q14) (RankCircuits.Cash.L.refute _ _ q162)
       (RankCircuits.Cash.L.negD _ _ 2 q184 q182) (@RankCircuits.Cash.L.negD ℝ _ _ _ 5 (@RankCircuits.Cash.Proof.both ℝ _ q10 q16 q159 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _ (@Eq.refl Bool true))
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q15 _ _ (@Eq.refl Bool true)) q149) q5) rfl :); have q190 := (RankCircuits.Cash.L.negD _ _ _ q189 (RankCircuits.Cash.L.refute _ _ q186) :); have q192 := (@RankCircuits.Cash.L.unpackD ℝ q6
       (RankCircuits.Cash.Proof.node q159 q191) RankCircuits.Cash.Proof.Kind.gt q190 :); have q2045 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q192 q2042 q2044 :); (RankCircuits.Cash.Proof.hfalse q2045 :)
     exact Classical.byContradiction q2046)
  rows _ := by
    change (1-q e) * (Nat.card (Fin (l e))) * (1+t e)^(spec e).axes.card * (1+T.A k) ≤
      (Nat.card (Fin (T.rows k)) : ℝ)
    simpa [spec] using T.rows_ge k
  fx_cont _ _ := show Continuous (T.fee k) by unfold fee tangent; fun_prop
  fy_cont _ _ := show Continuous (T.dot k) by unfold dot; fun_prop
  fz_cont _ _ := show Continuous (T.fee k) by unfold fee tangent; fun_prop
  score_eq _ _ _ _ _ _ _ _ := T.charge _ _ _

/-- Selection: exclusive row assignment forces Y and Z tiles to match;
tangent score on X takes care of the remaining ambiguity. -/
theorem valid : T.cert.Valid (e.eps⁻¹ ^ 100) where
  range := T.range_problem
  spec := spec_ok e
  grouping _ _ _ := Iff.rfl
  block _ := T.block _
  chi _ _ _ _ _ _ _ _ _ _ := ⟨rfl,rfl⟩
  select := by
    intro a b c i j r i' r' j' edge p hp p' _ _ h
    change (T.rowMap ⟨b,r⟩, i') = (T.rowMap ⟨c,r'⟩, i) at edge
    have eq := T.rowMap.injective (Prod.mk.inj edge).1
    obtain rfl : b = c := congrArg Sigma.fst eq
    change T.fee a p + T.dot b p' ≤ T.fee b (p+p') at h
    rw [← T.charge b p p', add_le_add_iff_right] at h
    obtain rfl : a = b := x_select hp b h
    exact ⟨rfl,rfl,heq_of_eq (Prod.mk.inj edge).2.symm, (Sigma.mk.inj eq).2, HEq.rfl⟩

theorem claim (k : T.Key) :
    ((1-e.s^30)^2*l e) * (T.tile k).mass ≤ (T.B k).claim := by
  change _ ≤ Nat.card (Fin (l e)) * (Nat.card Unit : ℝ) * dens (I e) (T.Rx k) *
    ∏ i, ((1-e.s^40)*T.side i)
  calc
    _ = l e * ((1-e.s^30) * ((1-e.s^30) * (T.tile k).mass)) := by ring
    _ ≤ l e * ((1-e.s^40)^Fintype.card (I e) * (dens (I e) (T.Rx k) * ∏ i, T.side i)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (trim e (card_lt e)) (T.tile_mass k).2
          (mul_nonneg (trim30 e).le (T.tile k).mass_pos.le) (pow_nonneg (trim40 e).le _))
        (Nat.cast_nonneg _)
    _ = _ := by simp [Finset.prod_mul_distrib]; ring

set_option maxHeartbeats 4000000 in
private theorem losses :
    0 ≤ 1-10^4*q e ∧ 1-e.s^10 ≤ (1-10^4*q e)*(1-e.s^30)^2 := by
  have h : 0 ≤ 1-10^4*q e := by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                 let q3 := 1 - 10 ^ 4 * q e
                                 let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 let q6 := e.s
                                 let q7 := RankCircuits.Cash.Proof.pre q6 20 RankCircuits.Cash.Proof.eps
                                 let q8 := RankCircuits.Cash.Proof.leaf ⟨10000, 0, 0⟩ q7
                                 let q9 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q8) 1 RankCircuits.Cash.Proof.eps
                                 let q10 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                 have q11 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q8
                                 have q12 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
                                 have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q14 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q8 (RankCircuits.Cash.Proof.leaf
                                   ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q8 q13 (@RankCircuits.Cash.Proof.azl ℝ q5 q8)
                                 have q15 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                                 have q16 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 10)
                                 have q17 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                 have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q17 rfl
                                 have q19 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q18
                                 have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) q17 rfl
                                 have q21 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q19 q20
                                 have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 2 q17) rfl
                                 have q23 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q6 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q6))
                                   (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q6 _ _ _ 1 1 q17) rfl)) q22
                                 have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 4 1 q17) rfl
                                 have q25 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q23 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q24
                                 have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 5 5 q17) rfl
                                 have q27 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q25 q26
                                 have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 10 10 q17) rfl
                                 have q29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q28
                                 have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q7) rfl
                                 have q31 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q21 q29 q30
                                 have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q7 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
                                 have q33 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q31 q32) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
                                 have q36 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                 have q37 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q34 q35 q36
                                 have q38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg q3 _ _ q33 q37) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                 have q40 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q13 q32 q36
                                 have q42 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨10000, 0, 0⟩) rfl
                                 have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q7) rfl
                                 have q44 := RankCircuits.Cash.L.posScaleD _ _ _ _ q42 q43 (@RankCircuits.Cash.L.topD ℝ _ _)
                                 have q48 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                 have q49 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q51 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                 have q52 := RankCircuits.Cash.L.log2Upper _ _ q49 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q50 q51)
                                 have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q17 rfl
                                 have q54 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q54 rfl
                                 have q56 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q55 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q57 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q48 q56 (RankCircuits.Cash.L.packD _ _ q52)
                                 have q58 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q57
                                 have q59 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨9642636860776315250217, 0, 520831249999⟩) rfl
                                 have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9642636860776315250217, 0, 520831249999⟩) (⟨9642636860776315250217, 0, 520831249999⟩) q17 rfl
                                 have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨9642636860776315250217, 0, 520831249999⟩) (⟨0, 2225821470507888, 83332⟩) q54 rfl
                                 have q62 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q63 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q58 q59 q62
                                 have q64 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 83332⟩) rfl
                                 have q65 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q66 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                                 have q67 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl
                                 have q68 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q68 rfl
                                 have q70 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q70 rfl
                                 have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
                                 have q73 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q74 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q49 q65 q66 q67 q69 q71 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q72 q73) (@Eq.refl Bool true)
                                 have q75 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 83332⟩) (⟨1, 0, 0⟩) q75 rfl
                                 have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 0⟩) (⟨1, 0, 83332⟩) (⟨0, 193493, 83332⟩) q54 rfl
                                 have q78 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q76 q77 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q79 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q64 q78 (RankCircuits.Cash.L.packD _ _ q74)
                                 have q80 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 193493, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q79
                                 have q81 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨116, 0, 0⟩) rfl
                                 have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨116, 0, 0⟩) (⟨116, 0, 0⟩) q75 rfl
                                 have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 83332⟩) (⟨116, 0, 0⟩) (⟨0, 22445188, 83332⟩) q54 rfl
                                 have q84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q82 q83 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q85 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q80 q81 q84
                                 have q86 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 2225821470507888, 83332⟩) (⟨0, 22445188, 83332⟩) (⟨0, 2225821492953076, 83332⟩) rfl
                                 have q87 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨9642636860776315250217, 0, 520831249999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨116, 0, 0⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q88 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨9642636860776315250217, 0, 520831249999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                   ⟨116, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf
                                   ⟨0, 2225821492953076, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q89 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q87 q86 q88
                                 have q90 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q63 q85 q89
                                 let q92 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
                                 let q93 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q92
                                 let q94 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q93) 1 RankCircuits.Cash.Proof.eps
                                 have q95 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q93
                                 have q96 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl
                                 have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q17 rfl
                                 have q98 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                 have q99 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
                                 have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q17 rfl
                                 have q101 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                 have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q17 rfl
                                 have q103 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q104 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q49 q49 q66 q66 q102 q103
                                 have q105 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q104 q49 q99 q66 q100 q101
                                 have q106 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q105 q105 q96 q96 q97 q98
                                 have q107 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨125, 0, 0⟩) rfl
                                 have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨125, 0, 0⟩) (⟨15625, 0, 0⟩) q17 rfl
                                 have q109 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                 have q110 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨25, 0, 0⟩) rfl
                                 have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) q17 rfl
                                 have q112 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                 have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) q17 rfl
                                 have q114 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q115 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q65 q65 q67 q67 q113 q114
                                 have q116 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q115 q65 q110 q67 q111 q112
                                 have q117 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q116 q116 q107 q107 q108 q109
                                 have q118 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl
                                 have q119 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨15625, 0, 0⟩) rfl
                                 have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q17 rfl
                                 have q121 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q106 q117 q118 q119 q120 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                 have q122 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999⟩) rfl
                                 have q123 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
                                 have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                 have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                 have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                 have q127 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q125 q126 q36
                                 have q128 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q12 q121 q122 q123 q124 q127
                                 have q129 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                 have q130 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q93 (RankCircuits.Cash.Proof.leaf
                                   ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q93 q129 (@RankCircuits.Cash.Proof.azl ℝ q5 q93)
                                 have q131 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q36
                                 have q132 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q131 (@RankCircuits.Cash.Proof.azr ℝ q5 q93)
                                 have q133 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q132 (And.left (ssmall e))
                                 have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q17 rfl
                                 have q135 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q136 := RankCircuits.Cash.L.posScaleD _ _ _ _ q122 q134 q135
                                 have q137 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                 have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q17 rfl
                                 have q139 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 1000000) q138
                                 have q140 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q139 q134
                                 have q141 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 1000000) q140
                                 have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q143 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q142
                                 have q144 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q92)
                                 have q145 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q141 q143 q144
                                 have q146 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q145 (And.right (ssmall e))
                                 have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q92) rfl
                                 have q148 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q124 q147 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q149 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q123 q148 (RankCircuits.Cash.L.packD _ _ q146)
                                 have q150 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q92 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                 have q151 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q34 q150 q36
                                 have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q17 rfl
                                 have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q92) rfl
                                 have q154 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q93
                                 have q155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q152 q153 q154
                                 have q156 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q122 q155 (RankCircuits.Cash.L.negD _ _ _ q151 q149)
                                 have q157 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨6, 0, 0⟩) rfl
                                 have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q94) rfl
                                 have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q75 rfl
                                 have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q54 rfl
                                 have q161 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q159 q160 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 let q162 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q94
                                 have q163 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q162
                                 have q164 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q161 q158 q163
                                 have q166 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                 have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                 have q168 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q166 q167 q36
                                 have q169 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q168 (@RankCircuits.Cash.Proof.azl ℝ q5 q162)
                                 have q171 := fun (q91 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q94)) 1) =>
                                   have q165 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q157 q164 q91 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q95 q128 q130 q169 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q133) q136 q156 q165
                                                                                                            (@Eq.refl Bool true) :)
                                 have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q94 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                                 have q173 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q174 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q175 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q173 q174 q36
                                 have q176 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q175 q172 q36
                                 have q177 := RankCircuits.Cash.L.negD _ _ _ q176 (RankCircuits.Cash.L.refute _ _ q171)
                                 have q178 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q94)) RankCircuits.Cash.Proof.Kind.ge q177
                                 have q179 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨120, 0, 0⟩) rfl
                                 have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨120, 0, 0⟩) (⟨0, 20, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q94) rfl
                                 have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨120, 0, 0⟩) (⟨0, 120, 0⟩) q75 rfl
                                 have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨120, 0, 0⟩) (⟨0, 120, 0⟩) q54 rfl
                                 have q183 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q181 q182 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q184 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q94)
                                 have q185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q183 q180 q184
                                 have q186 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q178 q179 q185
                                 let q188 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 4 RankCircuits.Cash.Proof.eps)
                                 let q189 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q188) 1 RankCircuits.Cash.Proof.eps
                                 let q190 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q189
                                 let q191 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 5 RankCircuits.Cash.Proof.eps)
                                 let q192 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q191) 1 RankCircuits.Cash.Proof.eps
                                 let q193 := RankCircuits.Cash.Proof.node q190 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q192) q162)
                                 have q194 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q188
                                 have q195 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q191
                                 have q196 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q189 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q197 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q198 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q192
                                 have q199 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q197 (@RankCircuits.Cash.Proof.azr ℝ q5 q198)
                                 have q200 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q196 q199 (@RankCircuits.Cash.Proof.azl ℝ q5 q198)
                                 have q201 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q194 q95 q195 q24 (@RankCircuits.Cash.Proof.aj ℝ q5 q190 q162) q200
                                 let q205 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 2 RankCircuits.Cash.Proof.eps)
                                 have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q17) rfl
                                 have q208 := fun (q204 : RankCircuits.Cash.L.D q205 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q206 1 1 _ (RankCircuits.Cash.L.packD _ _ q133) (RankCircuits.Cash.L.packD _ _ q133) q204 rfl
                                 have q210 := fun (q203 : RankCircuits.Cash.L.D q188 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q208) (RankCircuits.Cash.L.refute _ _ q208) q203 rfl
                                 have q212 := fun (q202 : RankCircuits.Cash.L.D q191 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ 1 _ (RankCircuits.Cash.L.refute _ _ q210) (RankCircuits.Cash.L.packD _ _ q133) q202 rfl
                                 have q213 := @RankCircuits.Cash.L.weaken ℝ _ q191 1 3 rfl (RankCircuits.Cash.L.refute _ _ q212)
                                 have q214 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q189 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q215 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q192 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q216 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q217 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q192) q162 q198 (RankCircuits.Cash.Proof.leaf
                                   ⟨0, 1, 0⟩ q94) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q215 q216 q36
                                 have q218 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q214 q217 q36
                                 have q220 := fun (q187 : RankCircuits.Cash.L.D q193 3) => RankCircuits.Cash.L.orClash _ _ _ _ q201 q213 (RankCircuits.Cash.L.negD _ _ _ q218 q187)
                                 have q221 := @RankCircuits.Cash.L.unpackD ℝ q5 q193 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q220)
                                 have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q189) (@Eq.refl Bool true)
                                 have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q192) (@Eq.refl Bool true)
                                 have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q94) rfl
                                 let q225 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q192
                                 let q226 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q94
                                 have q227 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q223 q224 (@RankCircuits.Cash.Proof.aj ℝ q5 q225 q226)
                                 let q228 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q189
                                 have q229 := @RankCircuits.Cash.Proof.aj ℝ q5 q228 (RankCircuits.Cash.Proof.node q225 q226)
                                 have q230 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q222 q227 q229
                                 have q231 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q228
                                 let q232 := RankCircuits.Cash.Proof.node q228 (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q233 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q232
                                 have q234 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q231 q233
                                 have q235 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q94 (⟨0, 20, 0⟩) (⟨4, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                 let q236 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q94
                                 have q237 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q235 (@RankCircuits.Cash.Proof.aj ℝ q5 q225 q236)
                                 let q238 := RankCircuits.Cash.Proof.node q225 q236
                                 have q239 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q232) q238
                                 have q240 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q234 q237 q239
                                 have q241 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q186 (RankCircuits.Cash.Proof.heqMul _ _ _ q221 q230) q240
                                 have q242 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                 have q243 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                 have q244 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q245 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q243 q244
                                 have q246 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q49 q245)
                                 have q247 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q243 q174 q36
                                 have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q17 rfl
                                 have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q54 rfl
                                 have q250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q248 q249 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q251 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q242 q250 (RankCircuits.Cash.L.negD _ _ 1 q247 q246)
                                 have q252 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                 have q253 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q34 q252 q36
                                 have q254 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                   (RankCircuits.Cash.L.negD _ _ _ q253 q251)
                                 have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9642636860776315250217, 0, 520831249999⟩) (⟨0, 9642636860776315250217, 520831249999⟩) q17 rfl
                                 have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨9642636860776315250217, 0, 520831249999⟩) (⟨2225821502619704, 0, 83332⟩) q54 rfl
                                 have q257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q255 q256 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q258 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q254 q59 q257
                                 have q259 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 9642636860776315250217, 520831249999⟩ RankCircuits.Cash.Proof.eps)
                                 have q260 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 120, 0⟩) (⟨2225821502619704, 0, 83332⟩) (⟨2225821492619744, 0, 83332⟩) rfl
                                 have q261 := @RankCircuits.Cash.Proof.aj ℝ q5 q228 (RankCircuits.Cash.Proof.leaf ⟨2225821492619744, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q262 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q260 q261
                                 let q263 := RankCircuits.Cash.Proof.node q228 (RankCircuits.Cash.Proof.leaf ⟨2225821492619744, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q264 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 9642636860776315250217, 520831249999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                   ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q263
                                 have q265 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q259 q262 q264
                                 have q266 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 9642636860776315250217, 520831249999⟩ RankCircuits.Cash.Proof.eps)
                                   (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q263) q238
                                 have q267 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q265 q266
                                 have q268 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q241 q258 q267
                                 have q269 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨9642636860776315250217, 0, 520831249999⟩) (⟨0, 9642636860776315250217, 520831249999⟩) rfl
                                 have q270 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨116, 0, 0⟩) (⟨0, 120, 0⟩) (⟨0, 4, 0⟩) rfl
                                 have q271 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q269 q270 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                 have q272 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 2225821492953076, 83332⟩) (⟨2225821492619744, 0, 83332⟩) (⟨0, 4, 0⟩) rfl
                                 have q273 := @RankCircuits.Cash.Proof.aj ℝ q5 q228 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q274 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q272 q273
                                 let q275 := RankCircuits.Cash.Proof.node q228 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q276 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q275
                                 have q277 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q271 q274 q276
                                 have q278 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q275) q238
                                 have q279 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q277 q278
                                 have q280 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q90 q268 q279
                                 have q281 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
                                 let q282 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 10 RankCircuits.Cash.Proof.eps)
                                 have q283 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q282
                                 let q284 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                 have q285 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q284
                                 let q286 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q282) 1 RankCircuits.Cash.Proof.eps
                                 have q287 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q286 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q288 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q286 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q289 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q284) 1 RankCircuits.Cash.Proof.eps
                                 let q290 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q289
                                 have q291 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q288 (@RankCircuits.Cash.Proof.azl ℝ q5 q290)
                                 have q292 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q283 q285 q28 q287 q291
                                 have q293 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q289 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q294 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q288 q293 q36
                                 have q295 := RankCircuits.Cash.L.negD _ _ 4 q294 (RankCircuits.Cash.L.packD _ _ q292)
                                 have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q286) (@Eq.refl Bool true)
                                 have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q289) rfl
                                 let q298 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q286
                                 let q299 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q289
                                 have q300 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q296 q297 (@RankCircuits.Cash.Proof.aj ℝ q5 q298 q299)
                                 have q301 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q281 q300 q295
                                 have q302 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q298 q299) RankCircuits.Cash.Proof.Kind.eq q301
                                 have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q286) rfl
                                 have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q289) rfl
                                 have q305 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q286) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q289)
                                 have q306 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q303 q304 q305
                                 let q308 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q9) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q289)
                                 have q309 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q289 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q310 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                 have q311 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                 have q312 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q311 (@RankCircuits.Cash.Proof.azr ℝ q5 q10)
                                 have q313 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q310 q312 (@RankCircuits.Cash.Proof.azl ℝ q5 q10)
                                 have q314 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q313 q309 (@RankCircuits.Cash.Proof.azr ℝ q5 q10)
                                 have q315 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨16, 0, 0⟩) rfl
                                 have q316 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨625, 0, 0⟩) rfl
                                 have q317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨625, 0, 0⟩) (⟨10000, 0, 0⟩) q17 rfl
                                 have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q17 rfl
                                 have q319 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                 have q320 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q104 q104 q99 q99 q318 q319
                                 have q321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) (⟨625, 0, 0⟩) q17 rfl
                                 have q322 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                 have q323 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q115 q115 q110 q110 q321 q322
                                 have q324 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q325 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q320 q323 q315 q316 q317 q324
                                 have q326 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q290
                                 have q327 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q325 q285 q11 q30 q326 q314
                                 have q331 := fun (q329 : RankCircuits.Cash.L.D q282 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q212) (RankCircuits.Cash.L.refute _ _ q212) q329 rfl
                                 have q333 := fun (q328 : RankCircuits.Cash.L.D q284 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q331) (RankCircuits.Cash.L.refute _ _ q331) q328 rfl
                                 have q334 := @RankCircuits.Cash.L.weaken ℝ _ q284 1 3 rfl (RankCircuits.Cash.L.refute _ _ q333)
                                 have q335 := RankCircuits.Cash.L.posScaleD _ _ _ _ q42 q43 q334
                                 have q336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) q75 rfl
                                 have q337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
                                 have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) q54 rfl
                                 have q339 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q337 q338 (@RankCircuits.Cash.Proof.aj ℝ _ q10 _)
                                 have q340 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q10 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                 have q341 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q336 q339 q340
                                 have q342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q289) rfl
                                 have q343 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q341 q342 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q344 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q289 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                 have q345 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                 have q346 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q345 q174 q36
                                 have q347 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q173 q346 q36
                                 have q348 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q347 q344 q36
                                 have q351 := fun (q307 : RankCircuits.Cash.L.D q308 3) => have q349 := (RankCircuits.Cash.L.posScaleD _ _ _ 3 q99 q343 (RankCircuits.Cash.L.negD _ _ _ q348 q307) :);
                                   (RankCircuits.Cash.L.orClash _ _ _ _ q327 q335 q349 :)
                                 have q352 := @RankCircuits.Cash.L.unpackD ℝ q5 q308 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q351)
                                 have q353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q289) rfl
                                 have q354 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q75 rfl
                                 have q355 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
                                 have q356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q54 rfl
                                 have q357 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q355 q356 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 let q358 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                 let q359 := RankCircuits.Cash.Proof.node q358 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q360 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q359
                                 have q361 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q354 q357 q360
                                 have q362 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q359) q290
                                 have q363 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q361 q353 q362
                                 have q364 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q302 q306) (RankCircuits.Cash.Proof.heqMul _ _ _ q352 q363) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q290 _ _ _
                                   (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q290 _ _ q309 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 have q365 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q192 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q366 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q192 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q367 := @RankCircuits.Cash.Proof.left1 ℝ _ q298 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q192) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q192) RankCircuits.Cash.Proof.z q298 q366
                                   (@RankCircuits.Cash.Proof.azr ℝ q5 q298)
                                 have q368 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q195 q283 q26 q365 q367
                                 have q369 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q368)
                                 have q370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q286) rfl
                                 have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q192) rfl
                                 let q372 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q192
                                 have q373 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q286) q372
                                 have q374 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q370 q371 q373
                                 have q375 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q205
                                 have q376 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q94 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q377 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q94 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q378 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q205) 1 RankCircuits.Cash.Proof.eps
                                 have q379 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q378)
                                 have q380 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q377 q379
                                 have q381 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q95 q375 q206 q376 q380
                                 have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q378 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q383 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q94) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q378) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q94)
                                   (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q378) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q377 q382 q36
                                 have q384 := RankCircuits.Cash.L.negD _ _ 4 q383 (RankCircuits.Cash.L.packD _ _ q381)
                                 have q385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q94) rfl
                                 have q386 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q378) (@Eq.refl Bool true)
                                 let q387 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q378
                                 have q388 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q385 q386 (@RankCircuits.Cash.Proof.aj ℝ q5 q162 q387)
                                 have q389 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q281 q388 q384
                                 have q390 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q162 q387) RankCircuits.Cash.Proof.Kind.eq q389
                                 have q391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q94) rfl
                                 have q392 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q378) rfl
                                 let q393 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q94
                                 have q394 := @RankCircuits.Cash.Proof.aj ℝ q5 q393 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q378)
                                 have q395 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q391 q392 q394
                                 have q396 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q378 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q397 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q378 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q398 := @RankCircuits.Cash.Proof.left1 ℝ _ q190 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q378) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q378) RankCircuits.Cash.Proof.z q190 q397
                                   (@RankCircuits.Cash.Proof.azr ℝ q5 q190)
                                 have q399 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q375 q194 q22 q396 q398
                                 have q400 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q399)
                                 have q401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q189) rfl
                                 have q402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q378) rfl
                                 let q403 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q189
                                 have q404 := @RankCircuits.Cash.Proof.aj ℝ q5 q403 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q378)
                                 have q405 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q401 q402 q404
                                 have q406 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q390 q395) (RankCircuits.Cash.Proof.heqMul _ _ _ q400 q405) (@RankCircuits.Cash.Proof.right1 ℝ _ q403 _ _ q393 _
                                   (@RankCircuits.Cash.Proof.left1 ℝ _ q393 _ _ _ q393 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q378 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q393)) (@RankCircuits.Cash.Proof.aj ℝ _ q403 q393))
                                 have q407 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q369 q374) q406 (@RankCircuits.Cash.Proof.right1 ℝ _ q403 q393 _ _ _
                                   (@RankCircuits.Cash.Proof.left1 ℝ _ _ q372 q393 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q372 q393) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q403 _))
                                 let q408 := RankCircuits.Cash.Proof.node q358 q403
                                 have q409 := @RankCircuits.Cash.Proof.aj ℝ q5 q408 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q410 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q358 q403) q409
                                 let q411 := RankCircuits.Cash.Proof.node q408 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q412 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q411
                                 have q413 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q410 q412
                                 have q414 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q286 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 let q415 := RankCircuits.Cash.Proof.node q372 q393
                                 have q416 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q414 (@RankCircuits.Cash.Proof.azl ℝ q5 q415)
                                 have q417 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q411) q415
                                 have q418 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q413 q416 q417
                                 have q419 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q364 q407 q418
                                 have q420 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q189 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                 have q421 := @RankCircuits.Cash.Proof.right1 ℝ _ q358 q403 q228 RankCircuits.Cash.Proof.z q358 q420 (@RankCircuits.Cash.Proof.azr ℝ q5 q358)
                                 have q422 := @RankCircuits.Cash.Proof.both ℝ _ q228 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q408 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q358 RankCircuits.Cash.Proof.z q358 q421 q311 (@RankCircuits.Cash.Proof.azr ℝ q5 q358)
                                 have q423 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q310 q422 (@RankCircuits.Cash.Proof.azl ℝ q5 q358)
                                 have q424 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q192 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                 have q425 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q94 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                 have q426 := @RankCircuits.Cash.Proof.both ℝ _ q225 q236 q372 q393 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q424 q425 q36
                                 have q427 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q275) q238 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q411) q415 q358 RankCircuits.Cash.Proof.z q358 q423 q426 (@RankCircuits.Cash.Proof.azr ℝ q5 q358)
                                 have q428 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q280 q419 q427
                                 have q429 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q431 := fun (q1 : ¬0 ≤ q3) => have q39 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q38 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                   have q41 := (RankCircuits.Cash.L.negD _ _ 1 q40 (RankCircuits.Cash.L.packD _ _ q39) :); have q46 := (fun (q4 : RankCircuits.Cash.L.D q10 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q11 q12 q14
                                   (@RankCircuits.Cash.Proof.azr ℝ q5 q10) _ 1 1 _ q44 (RankCircuits.Cash.L.packD _ _ q15) (RankCircuits.Cash.L.negD _ _ 2 q37 q41) q4 (@Eq.refl Bool true) :);
                                   have q47 := (@RankCircuits.Cash.L.unpackD ℝ q5 q10 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q46) :);
                                   have q430 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q47 q428 q429 :); (RankCircuits.Cash.Proof.hfalse q430 :)
                                 exact Classical.byContradiction q431)
  refine ⟨h, le_trans ?_ (mul_le_mul_of_nonneg_left
    (show 1-2*e.s^30 ≤ (1-e.s^30)^2 by nlinarith only [sq_nonneg (e.s^30)]) h)⟩
  have a : 2*10^4*q e ≤ e.s^10 := by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                      let q4 := e.s
                                      let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      let q7 := RankCircuits.Cash.Proof.pre q4 20 RankCircuits.Cash.Proof.eps
                                      let q8 := RankCircuits.Cash.Proof.leaf ⟨20000, 0, 0⟩ q7
                                      let q9 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q8) 1 RankCircuits.Cash.Proof.eps
                                      let q10 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                      let q11 := RankCircuits.Cash.Proof.pre q4 10 RankCircuits.Cash.Proof.eps
                                      let q12 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                      let q13 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q12) 1 RankCircuits.Cash.Proof.eps
                                      let q14 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                                      let q15 := RankCircuits.Cash.Proof.node q10 q14
                                      have q16 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q8
                                      have q17 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q12
                                      have q19 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
                                      have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 5 5 q19) rfl
                                      let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 5 RankCircuits.Cash.Proof.eps)
                                      have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 1 q19) rfl
                                      let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 4 RankCircuits.Cash.Proof.eps)
                                      have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q19) rfl
                                      let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 RankCircuits.Cash.Proof.eps)
                                      have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q19) rfl
                                      have q30 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)
                                        (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
                                      have q32 := fun (q27 : RankCircuits.Cash.L.D q28 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q29 1 1 _ (RankCircuits.Cash.L.packD _ _ q30) (RankCircuits.Cash.L.packD _ _ q30) q27 rfl
                                      have q34 := fun (q24 : RankCircuits.Cash.L.D q25 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q32) (RankCircuits.Cash.L.refute _ _ q32) q24 rfl
                                      have q36 := fun (q21 : RankCircuits.Cash.L.D q22 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ 1 _ (RankCircuits.Cash.L.refute _ _ q34) (RankCircuits.Cash.L.packD _ _ q30) q21 rfl
                                      have q38 := fun (q18 : RankCircuits.Cash.L.D q12 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q36) (RankCircuits.Cash.L.refute _ _ q36) q18 rfl
                                      have q39 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨20000, 0, 0⟩) rfl
                                      have q40 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 19999⟩) rfl
                                      have q41 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 10)
                                      have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q19 rfl
                                      have q43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q41 q42
                                      have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) q19 rfl
                                      have q45 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q43 q44
                                      have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨20000, 0, 0⟩) q19 rfl
                                      have q47 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) q45 q46
                                      have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q4 1 _ q28 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 _
                                        (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)) q29) q26
                                      have q49 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q48 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q23
                                      have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q49 q20
                                      have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 10 10 q19) rfl
                                      have q52 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q50 q51
                                      have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q7) rfl
                                      have q54 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q47 q52 q53
                                      have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q56 := @RankCircuits.Cash.Proof.aj ℝ q6 q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                      have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q54 (RankCircuits.Cash.Proof.normNeg _ _ _ q50 q55) q56
                                      have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20000, 0, 0⟩) (⟨1, 0, 19999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q7) rfl
                                      have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 19999⟩) (⟨0, 1, 19999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q11) rfl
                                      have q61 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q60 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20000, 0, 0⟩) (⟨20000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q7) rfl
                                      have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 19999⟩) (⟨20000, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q11) rfl
                                      have q65 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q63 q64 q56
                                      have q67 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q68 := @RankCircuits.Cash.Proof.left1 ℝ _ q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11) q12 RankCircuits.Cash.Proof.z q8 q67 (@RankCircuits.Cash.Proof.azr ℝ q6 q8)
                                      have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q70 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                                      have q71 := @RankCircuits.Cash.Proof.left1 ℝ _ q10 q14 q70 RankCircuits.Cash.Proof.z q10 q69 (@RankCircuits.Cash.Proof.azr ℝ q6 q10)
                                      have q72 := RankCircuits.Cash.L.posScaleD _ _ _ _ q39 q63 (@RankCircuits.Cash.L.topD ℝ _ _)
                                      have q76 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 83332⟩) rfl
                                      have q77 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q78 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q79 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl
                                      have q80 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨5, 0, 0⟩) rfl
                                      have q81 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q81 rfl
                                      have q83 := @RankCircuits.Cash.Proof.epsL ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q83 rfl
                                      have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
                                      have q86 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q87 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q77 q78 q79 q80 q82 q84 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q85 q86) (@Eq.refl Bool true)
                                      have q88 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 83332⟩) (⟨1, 0, 0⟩) q88 rfl
                                      have q90 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 0⟩) (⟨1, 0, 83332⟩) (⟨0, 193493, 83332⟩) q90 rfl
                                      have q92 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q89 q91 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q93 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q76 q92 (RankCircuits.Cash.L.packD _ _ q87)
                                      have q94 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 193493, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q93
                                      have q95 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨56, 0, 0⟩) rfl
                                      have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨56, 0, 0⟩) (⟨56, 0, 0⟩) q88 rfl
                                      have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 83332⟩) (⟨56, 0, 0⟩) (⟨0, 10835608, 83332⟩) q90 rfl
                                      have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q99 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q94 q95 q98
                                      let q101 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                                      let q102 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101
                                      let q103 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q102) 1 RankCircuits.Cash.Proof.eps
                                      have q104 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q102
                                      have q105 := @RankCircuits.Cash.L.linkOne ℝ q6 RankCircuits.Cash.L.Rules.realLaw
                                      have q106 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl
                                      have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q19 rfl
                                      have q108 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                      have q109 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl
                                      have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q19 rfl
                                      have q111 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                      have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q19 rfl
                                      have q113 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q114 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q77 q77 q79 q79 q112 q113
                                      have q115 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q114 q77 q109 q79 q110 q111
                                      have q116 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q115 q115 q106 q106 q107 q108
                                      have q117 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨125, 0, 0⟩) rfl
                                      have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨125, 0, 0⟩) (⟨15625, 0, 0⟩) q19 rfl
                                      have q119 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                      have q120 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨25, 0, 0⟩) rfl
                                      have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) q19 rfl
                                      have q122 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                      have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) q19 rfl
                                      have q124 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q125 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q78 q78 q80 q80 q123 q124
                                      have q126 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q125 q78 q120 q80 q121 q122
                                      have q127 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q126 q126 q117 q117 q118 q119
                                      have q128 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl
                                      have q129 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨15625, 0, 0⟩) rfl
                                      have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q19 rfl
                                      have q131 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q116 q127 q128 q129 q130 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                      have q132 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999⟩) rfl
                                      have q133 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl
                                      have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                      have q135 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                      have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                      have q137 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
                                      have q138 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q135 q136 q137
                                      have q139 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q105 q131 q132 q133 q134 q138
                                      have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                      have q141 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q102 (RankCircuits.Cash.Proof.leaf
                                        ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q102 q140 (@RankCircuits.Cash.Proof.azl ℝ q6 q102)
                                      have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q19 rfl
                                      have q143 := @RankCircuits.Cash.L.topD ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q144 := RankCircuits.Cash.L.posScaleD _ _ _ _ q132 q142 q143
                                      have q145 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                      have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q19 rfl
                                      have q147 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 1000000) q146
                                      have q148 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q147 q142
                                      have q149 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 1 1000000) q148
                                      have q150 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q151 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q150
                                      have q152 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q101)
                                      have q153 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q149 q151 q152
                                      have q154 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q153 (And.right (ssmall e))
                                      have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q101) rfl
                                      have q156 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q134 q155 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q157 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q133 q156 (RankCircuits.Cash.L.packD _ _ q154)
                                      have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q159 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q101 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                      have q160 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q158 q159 q137
                                      have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q19 rfl
                                      have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q101) rfl
                                      have q163 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q102
                                      have q164 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q161 q162 q163
                                      have q165 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q132 q164 (RankCircuits.Cash.L.negD _ _ _ q160 q157)
                                      have q166 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨6, 0, 0⟩) rfl
                                      have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q103) rfl
                                      have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q88 rfl
                                      have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q90 rfl
                                      have q170 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q168 q169 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      let q171 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q103
                                      have q172 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q171
                                      have q173 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q167 q172
                                      have q175 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                      have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                      have q177 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q175 q176 q137
                                      have q178 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q177 (@RankCircuits.Cash.Proof.azl ℝ q6 q171)
                                      have q180 := fun (q100 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q103)) 1) =>
                                        have q174 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q166 q173 q100 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q104 q139 q141 q178 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q30) q144 q165 q174
                                                                                                                  (@Eq.refl Bool true) :)
                                      have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q103 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                                      have q182 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q183 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q184 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q182 q183 q137
                                      have q185 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q184 q181 q137
                                      have q186 := RankCircuits.Cash.L.negD _ _ _ q185 (RankCircuits.Cash.L.refute _ _ q180)
                                      have q187 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q103)) RankCircuits.Cash.Proof.Kind.ge q186
                                      have q188 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨60, 0, 0⟩) rfl
                                      have q189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨60, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q103) rfl
                                      have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨60, 0, 0⟩) (⟨0, 60, 0⟩) q88 rfl
                                      have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨60, 0, 0⟩) (⟨0, 60, 0⟩) q90 rfl
                                      have q192 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q190 q191 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q193 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q103)
                                      have q194 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q192 q189 q193
                                      have q195 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q187 q188 q194
                                      let q197 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q25) 1 RankCircuits.Cash.Proof.eps
                                      let q198 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q197
                                      let q199 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q22) 1 RankCircuits.Cash.Proof.eps
                                      let q200 := RankCircuits.Cash.Proof.node q198 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q199) q171)
                                      have q201 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q25
                                      have q202 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q22
                                      have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q197 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q205 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q199
                                      have q206 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q204 (@RankCircuits.Cash.Proof.azr ℝ q6 q205)
                                      have q207 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q203 q206 (@RankCircuits.Cash.Proof.azl ℝ q6 q205)
                                      have q208 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q201 q104 q202 q23 (@RankCircuits.Cash.Proof.aj ℝ q6 q198 q171) q207
                                      have q209 := @RankCircuits.Cash.L.weaken ℝ _ q22 1 3 rfl (RankCircuits.Cash.L.refute _ _ q36)
                                      have q210 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q197 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q211 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q199 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q212 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q213 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q199) q171 q205 (RankCircuits.Cash.Proof.leaf
                                        ⟨0, 1, 0⟩ q103) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q211 q212 q137
                                      have q214 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q210 q213 q137
                                      have q216 := fun (q196 : RankCircuits.Cash.L.D q200 3) => RankCircuits.Cash.L.orClash _ _ _ _ q208 q209 (RankCircuits.Cash.L.negD _ _ _ q214 q196)
                                      have q217 := @RankCircuits.Cash.L.unpackD ℝ q6 q200 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q216)
                                      have q218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q197) (@Eq.refl Bool true)
                                      have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q199) (@Eq.refl Bool true)
                                      have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q103) rfl
                                      let q221 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q199
                                      let q222 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q103
                                      have q223 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q219 q220 (@RankCircuits.Cash.Proof.aj ℝ q6 q221 q222)
                                      let q224 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q197
                                      have q225 := @RankCircuits.Cash.Proof.aj ℝ q6 q224 (RankCircuits.Cash.Proof.node q221 q222)
                                      have q226 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q218 q223 q225
                                      have q227 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q224
                                      let q228 := RankCircuits.Cash.Proof.node q224 (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q229 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q228
                                      have q230 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q227 q229
                                      have q231 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q103 (⟨0, 10, 0⟩) (⟨2, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                      let q232 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q103
                                      have q233 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q231 (@RankCircuits.Cash.Proof.aj ℝ q6 q221 q232)
                                      let q234 := RankCircuits.Cash.Proof.node q221 q232
                                      have q235 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q228) q234
                                      have q236 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q230 q233 q235
                                      have q237 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q195 (RankCircuits.Cash.Proof.heqMul _ _ _ q217 q226) q236
                                      have q238 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                                      have q239 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                      have q240 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q241 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q239 q240
                                      have q242 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q77 q241)
                                      have q243 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q239 q183 q137
                                      have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q19 rfl
                                      have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q90 rfl
                                      have q246 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q244 q245 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q247 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q238 q246 (RankCircuits.Cash.L.negD _ _ 1 q243 q242)
                                      have q248 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                      have q249 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q158 q248 q137
                                      have q250 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                        (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                        (RankCircuits.Cash.L.negD _ _ _ q249 q247)
                                      have q251 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨37040340608147910430683, 0, 4166649999999⟩) rfl
                                      have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨37040340608147910430683, 0, 4166649999999⟩) (⟨0, 37040340608147910430683, 4166649999999⟩) q19 rfl
                                      have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨37040340608147910430683, 0, 4166649999999⟩) (⟨1068758315027637, 0, 83332⟩) q90 rfl
                                      have q254 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q252 q253 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q255 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q250 q251 q254
                                      have q256 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 37040340608147910430683, 4166649999999⟩ RankCircuits.Cash.Proof.eps)
                                      have q257 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 60, 0⟩) (⟨1068758315027637, 0, 83332⟩) (⟨1068758310027657, 0, 83332⟩) rfl
                                      have q258 := @RankCircuits.Cash.Proof.aj ℝ q6 q224 (RankCircuits.Cash.Proof.leaf ⟨1068758310027657, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q259 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q257 q258
                                      let q260 := RankCircuits.Cash.Proof.node q224 (RankCircuits.Cash.Proof.leaf ⟨1068758310027657, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q261 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 37040340608147910430683, 4166649999999⟩ RankCircuits.Cash.Proof.eps)
                                        (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q260
                                      have q262 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q256 q259 q261
                                      have q263 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                        ⟨0, 37040340608147910430683, 4166649999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 60, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q260) q234
                                      have q264 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q262 q263
                                      have q265 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q237 q255 q264
                                      have q266 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨56, 0, 0⟩) (⟨0, 60, 0⟩) (⟨0, 4, 0⟩) rfl
                                      have q267 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 37040340608147910430683, 4166649999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩
                                        (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q268 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q266 q267
                                      have q269 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 10835608, 83332⟩) (⟨1068758310027657, 0, 83332⟩) (⟨1068758299192049, 0, 83332⟩) rfl
                                      have q270 := @RankCircuits.Cash.Proof.aj ℝ q6 q224 (RankCircuits.Cash.Proof.leaf ⟨1068758299192049, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q271 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q269 q270
                                      let q272 := RankCircuits.Cash.Proof.node q224 (RankCircuits.Cash.Proof.leaf ⟨1068758299192049, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q273 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 37040340608147910430683, 4166649999999⟩ RankCircuits.Cash.Proof.eps)
                                        (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q272
                                      have q274 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q268 q271 q273
                                      have q275 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                        ⟨0, 37040340608147910430683, 4166649999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q272) q234
                                      have q276 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q274 q275
                                      have q277 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q99 q265 q276
                                      have q278 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl
                                      have q279 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q280 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                      have q281 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q280
                                      have q282 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q283 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q280) 1 RankCircuits.Cash.Proof.eps
                                      let q284 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q283
                                      have q285 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q282 (@RankCircuits.Cash.Proof.azl ℝ q6 q284)
                                      have q286 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q17 q281 q51 q279 q285
                                      have q287 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q283 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q288 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q282 q287 q137
                                      have q289 := RankCircuits.Cash.L.negD _ _ 4 q288 (RankCircuits.Cash.L.packD _ _ q286)
                                      have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q13) rfl
                                      have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q283) rfl
                                      have q292 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q290 q291 (@RankCircuits.Cash.Proof.aj ℝ _ q70 _)
                                      have q293 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q278 q292 q289
                                      have q294 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q70 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q283)) RankCircuits.Cash.Proof.Kind.eq q293
                                      have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q13) rfl
                                      have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q283) rfl
                                      have q297 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q295 q296 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      let q299 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q9) (RankCircuits.Cash.Proof.leaf ⟨5, 0, 3⟩
                                        (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) (RankCircuits.Cash.Proof.leaf
                                        ⟨1, 0, 3⟩ q283)
                                      have q300 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨32, 0, 0⟩) rfl
                                      have q301 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨625, 0, 0⟩) rfl
                                      have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨625, 0, 0⟩) (⟨20000, 0, 0⟩) q19 rfl
                                      have q303 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨16, 0, 0⟩) rfl
                                      have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q19 rfl
                                      have q305 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                      have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q19 rfl
                                      have q307 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                      have q308 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q114 q114 q109 q109 q306 q307
                                      have q309 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q308 q77 q303 q79 q304 q305
                                      have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨25, 0, 0⟩) (⟨625, 0, 0⟩) q19 rfl
                                      have q311 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                      have q312 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q125 q125 q120 q120 q310 q311
                                      have q313 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q314 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q309 q312 q300 q301 q302 q313
                                      have q315 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q283 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q316 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                      have q317 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
                                      have q318 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q317 (@RankCircuits.Cash.Proof.azr ℝ q6 q10)
                                      have q319 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q316 q318 (@RankCircuits.Cash.Proof.azl ℝ q6 q10)
                                      have q320 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q319 q315 (@RankCircuits.Cash.Proof.azr ℝ q6 q10)
                                      have q321 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q314 q281 q16 q53 (@RankCircuits.Cash.Proof.aj ℝ _ _ q284) q320
                                      have q324 := fun (q322 : RankCircuits.Cash.L.D q280 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q51 _ _ _ (RankCircuits.Cash.L.refute _ _ q38) (RankCircuits.Cash.L.refute _ _ q38) q322 rfl
                                      have q325 := @RankCircuits.Cash.L.weaken ℝ _ q280 1 3 rfl (RankCircuits.Cash.L.refute _ _ q324)
                                      have q326 := RankCircuits.Cash.L.posScaleD _ _ _ _ q39 q63 q325
                                      have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) q88 rfl
                                      have q328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q9) rfl
                                      have q329 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 5, 3⟩) (⟨4, 0, 0⟩) (⟨0, 5, 0⟩) q90 rfl
                                      have q330 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q328 q329 (@RankCircuits.Cash.Proof.aj ℝ _ q10 _)
                                      have q331 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q10 (RankCircuits.Cash.Proof.leaf ⟨0, 5, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                      have q332 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q327 q330 q331
                                      have q333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q283) rfl
                                      have q334 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q332 q333 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q335 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q283 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                      have q336 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                      have q337 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨5, 0, 3⟩) (⟨0, 5, 3⟩) rfl
                                      have q338 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q336 q337 q137
                                      have q339 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q182 q338 q137
                                      have q340 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q339 q335 q137
                                      have q343 := fun (q298 : RankCircuits.Cash.L.D q299 3) => have q341 := (RankCircuits.Cash.L.posScaleD _ _ _ 3 q109 q334 (RankCircuits.Cash.L.negD _ _ _ q340 q298) :);
                                        (RankCircuits.Cash.L.orClash _ _ _ _ q321 q326 q341 :)
                                      have q344 := @RankCircuits.Cash.L.unpackD ℝ q6 q299 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q343)
                                      have q345 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q283) rfl
                                      have q346 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q88 rfl
                                      have q347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q9) rfl
                                      have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨5, 0, 3⟩) (⟨4, 0, 0⟩) (⟨5, 0, 0⟩) q90 rfl
                                      have q349 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q347 q348 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      let q350 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                      let q351 := RankCircuits.Cash.Proof.node q350 (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q352 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q351
                                      have q353 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q346 q349 q352
                                      have q354 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q351) q284
                                      have q355 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q353 q345 q354
                                      have q356 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q294 q297) (RankCircuits.Cash.Proof.heqMul _ _ _ q344 q355) (@RankCircuits.Cash.Proof.right1 ℝ _ _ q284 _ _ _
                                        (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q284 _ _ q315 (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      have q357 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q199 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q358 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q199 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q359 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q199
                                      have q360 := @RankCircuits.Cash.Proof.left1 ℝ _ q70 q221 q359 RankCircuits.Cash.Proof.z q70 q358 (@RankCircuits.Cash.Proof.azr ℝ q6 q70)
                                      have q361 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q202 q17 q20 q357 q360
                                      have q362 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q361)
                                      have q363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q13) rfl
                                      have q364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q199) rfl
                                      have q365 := @RankCircuits.Cash.Proof.mulL ℝ _ q70 q221 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q14 q359 (RankCircuits.Cash.Proof.node q14 q359) q363 q364
                                        (@RankCircuits.Cash.Proof.aj ℝ q6 q14 q359)
                                      have q366 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                                      have q367 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q368 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                      have q369 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q367 q368
                                      have q370 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q77 q369)
                                      have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q19 rfl
                                      have q372 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q90 rfl
                                      have q373 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q371 q372 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q374 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q366 q373 q370
                                      have q375 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                        (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q374
                                      have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨37040340608147910430683, 0, 4166649999999⟩) (⟨37040340608147910430683, 0, 4166649999999⟩) q19 rfl
                                      have q377 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨37040340608147910430683, 0, 4166649999999⟩) (⟨0, 1068758299608714, 83332⟩) q90 rfl
                                      have q378 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q376 q377 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q379 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q375 q251 q378
                                      have q380 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw q28
                                      have q381 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q103 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q103 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      let q383 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q28) 1 RankCircuits.Cash.Proof.eps
                                      have q384 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q383)
                                      have q385 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q382 q384
                                      have q386 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q104 q380 q29 q381 q385
                                      have q387 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q383 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q388 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q103) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q383) q222 (RankCircuits.Cash.Proof.leaf
                                        ⟨0, 1, 0⟩ q383) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q382 q387 q137
                                      have q389 := RankCircuits.Cash.L.negD _ _ 4 q388 (RankCircuits.Cash.L.packD _ _ q386)
                                      have q390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q103) rfl
                                      have q391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q383) (@Eq.refl Bool true)
                                      let q392 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q383
                                      have q393 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q390 q391 (@RankCircuits.Cash.Proof.aj ℝ q6 q171 q392)
                                      have q394 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q278 q393 q389
                                      have q395 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q171 q392) RankCircuits.Cash.Proof.Kind.eq q394
                                      have q396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q103) rfl
                                      have q397 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q383) rfl
                                      let q398 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q103
                                      have q399 := @RankCircuits.Cash.Proof.aj ℝ q6 q398 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q383)
                                      have q400 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q396 q397 q399
                                      have q401 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q383 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q402 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q383 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                      have q403 := @RankCircuits.Cash.Proof.left1 ℝ _ q198 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q383) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q383) RankCircuits.Cash.Proof.z q198 q402
                                        (@RankCircuits.Cash.Proof.azr ℝ q6 q198)
                                      have q404 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q380 q201 q26 q401 q403
                                      have q405 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q404)
                                      have q406 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q197) rfl
                                      have q407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q383) rfl
                                      let q408 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q197
                                      have q409 := @RankCircuits.Cash.Proof.aj ℝ q6 q408 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q383)
                                      have q410 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q406 q407 q409
                                      have q411 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q395 q400) (RankCircuits.Cash.Proof.heqMul _ _ _ q405 q410) (@RankCircuits.Cash.Proof.right1 ℝ _ q408 _ _ q398 _
                                        (@RankCircuits.Cash.Proof.left1 ℝ _ q398 _ _ _ q398 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q383 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q398))
                                        (@RankCircuits.Cash.Proof.aj ℝ _ q408 q398))
                                      have q412 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q379 q411 (@RankCircuits.Cash.Proof.right0 ℝ _ q408 q398 _ _ _
                                        (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q408 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q408) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q398))
                                      have q413 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q362 q365) q412 (@RankCircuits.Cash.Proof.right1 ℝ _ _ q398 _ _ _
                                        (@RankCircuits.Cash.Proof.left1 ℝ _ q14 q359 q398 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q359 q398) (@RankCircuits.Cash.Proof.aj ℝ _ q14 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                      have q414 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨37040340608147910430683, 0, 4166649999999⟩ RankCircuits.Cash.Proof.eps)
                                      have q415 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨5, 0, 0⟩) (⟨0, 1068758299608714, 83332⟩) (⟨0, 1068758299192049, 83332⟩) rfl
                                      let q416 := RankCircuits.Cash.Proof.node q350 q408
                                      have q417 := @RankCircuits.Cash.Proof.aj ℝ q6 q416 (RankCircuits.Cash.Proof.leaf ⟨0, 1068758299192049, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q418 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q350 q408) q415 q417
                                      let q419 := RankCircuits.Cash.Proof.node q416 (RankCircuits.Cash.Proof.leaf ⟨0, 1068758299192049, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                      have q420 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨37040340608147910430683, 0, 4166649999999⟩ RankCircuits.Cash.Proof.eps)
                                        (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q419
                                      have q421 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q414 q418 q420
                                      have q422 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q13 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q423 := RankCircuits.Cash.Proof.node q359 q398
                                      have q424 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q422 (@RankCircuits.Cash.Proof.aj ℝ q6 q70 q423)
                                      have q425 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                        ⟨37040340608147910430683, 0, 4166649999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q419) (RankCircuits.Cash.Proof.node q70 q423)
                                      have q426 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q421 q424 q425
                                      have q427 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q356 q413 q426
                                      have q428 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 37040340608147910430683, 4166649999999⟩) (⟨37040340608147910430683, 0, 4166649999999⟩) rfl
                                      have q429 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q428 q316 q137
                                      have q430 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q197 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                      have q431 := @RankCircuits.Cash.Proof.right1 ℝ _ q350 q408 q224 RankCircuits.Cash.Proof.z q350 q430 (@RankCircuits.Cash.Proof.azr ℝ q6 q350)
                                      have q432 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨1068758299192049, 0, 83332⟩) (⟨0, 1068758299192049, 83332⟩) rfl
                                      have q433 := @RankCircuits.Cash.Proof.both ℝ _ q224 (RankCircuits.Cash.Proof.leaf ⟨1068758299192049, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q416 (RankCircuits.Cash.Proof.leaf ⟨0, 1068758299192049, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                        (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q350 RankCircuits.Cash.Proof.z q350 q431 q432 (@RankCircuits.Cash.Proof.azr ℝ q6 q350)
                                      have q434 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q429 q433 (@RankCircuits.Cash.Proof.azl ℝ q6 q350)
                                      have q435 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q103 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                      have q436 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q358 q435 q137
                                      have q437 := @RankCircuits.Cash.Proof.right1 ℝ _ q70 q423 q234 RankCircuits.Cash.Proof.z q70 q436 (@RankCircuits.Cash.Proof.azr ℝ q6 q70)
                                      have q438 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                        ⟨0, 37040340608147910430683, 4166649999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q272) q234 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                        ⟨37040340608147910430683, 0, 4166649999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q419) (RankCircuits.Cash.Proof.node q70 q423) q350 q70 (RankCircuits.Cash.Proof.node q350 q70) q434 q437
                                        (@RankCircuits.Cash.Proof.aj ℝ q6 q350 q70)
                                      have q439 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q277 q427 q438
                                      have q440 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q441 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q440 q69 q137
                                      have q443 := fun (q1 : (¬2 * 10 ^ 4 * q e ≤ q4 ^ 10 :)) => have q58 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q57 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                        have q62 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q40 q61 (RankCircuits.Cash.L.packD _ _ q58) :); have q66 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q39 q65 q62 :); have q74 := (fun
                                        (q5 : RankCircuits.Cash.L.D q15 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q16 q17 q68 q71 _ _ _ _ q72 (RankCircuits.Cash.L.refute _ _ q38) q66 q5 (@Eq.refl Bool true) :);
                                        have q75 := (@RankCircuits.Cash.L.unpackD ℝ q6 q15 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q74) :);
                                        have q442 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q75 q439 q441 :); (RankCircuits.Cash.Proof.hfalse q442 :)
                                      exact Classical.byContradiction q443)
  have b : 4*e.s^30 ≤ e.s^10 := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                    let q3 := e.s
                                    let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                    let q6 := RankCircuits.Cash.Proof.pre q3 30 RankCircuits.Cash.Proof.eps
                                    let q7 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q6
                                    let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
                                    let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                    let q10 := RankCircuits.Cash.Proof.pre q3 10 RankCircuits.Cash.Proof.eps
                                    let q11 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                    let q12 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q11) 1 RankCircuits.Cash.Proof.eps
                                    let q13 := RankCircuits.Cash.Proof.node q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                    have q14 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q7
                                    have q15 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q11
                                    have q17 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                    have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5 5 q17) rfl
                                    let q20 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 5 RankCircuits.Cash.Proof.eps)
                                    have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q17) rfl
                                    let q23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 4 RankCircuits.Cash.Proof.eps)
                                    have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q17) rfl
                                    let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)
                                    have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q17) rfl
                                    have q28 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)
                                      (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
                                    have q30 := fun (q25 : RankCircuits.Cash.L.D q26 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q27 1 1 _ (RankCircuits.Cash.L.packD _ _ q28) (RankCircuits.Cash.L.packD _ _ q28) q25 rfl
                                    have q32 := fun (q22 : RankCircuits.Cash.L.D q23 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _ (RankCircuits.Cash.L.refute _ _ q30) (RankCircuits.Cash.L.refute _ _ q30) q22 rfl
                                    have q34 := fun (q19 : RankCircuits.Cash.L.D q20 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ 1 _ (RankCircuits.Cash.L.refute _ _ q32) (RankCircuits.Cash.L.packD _ _ q28) q19 rfl
                                    have q36 := fun (q16 : RankCircuits.Cash.L.D q11 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ _ _ (RankCircuits.Cash.L.refute _ _ q34) (RankCircuits.Cash.L.refute _ _ q34) q16 rfl
                                    have q37 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
                                    have q38 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl
                                    have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q17) rfl
                                    have q40 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q26 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)) q27)
                                      (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q39
                                    have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q17) rfl
                                    have q42 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q40 q41
                                    have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 1 q17) rfl
                                    have q44 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q43
                                    have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 7 7 q17) rfl
                                    have q46 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q45
                                    have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 14 1 q17) rfl
                                    have q48 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q46 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q47
                                    have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 15 15 q17) rfl
                                    have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q48 q49
                                    have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q6) rfl
                                    have q52 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 4) q50 q51
                                    have q53 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q26 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3)) q27) q24
                                    have q54 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q53 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q21
                                    have q55 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q54 q18
                                    have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q52 (RankCircuits.Cash.Proof.normNeg _ _ _ q55 q56) (@RankCircuits.Cash.Proof.aj ℝ _ q7 _)
                                    have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q6) rfl
                                    have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q10) rfl
                                    have q61 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q59 q60 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q6) rfl
                                    have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q10) rfl
                                    have q65 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q63 q64 (@RankCircuits.Cash.Proof.aj ℝ _ q7 _)
                                    have q67 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q68 := @RankCircuits.Cash.Proof.left1 ℝ _ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q11 RankCircuits.Cash.Proof.z q7 q67 (@RankCircuits.Cash.Proof.azr ℝ q5 q7)
                                    have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let q70 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                    have q71 := @RankCircuits.Cash.Proof.left1 ℝ _ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q12) q70 RankCircuits.Cash.Proof.z q9 q69 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
                                    have q72 := RankCircuits.Cash.L.posScaleD _ _ _ _ q37 q63 (@RankCircuits.Cash.L.topD ℝ _ _)
                                    have q76 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                    have q77 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                    have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q79 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                    have q80 := RankCircuits.Cash.L.log2Upper _ _ q77 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q78 q79)
                                    have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q17 rfl
                                    have q82 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    have q83 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q82 rfl
                                    have q84 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q81 q83 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q85 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q76 q84 (RankCircuits.Cash.L.packD _ _ q80)
                                    have q86 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                      (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q85
                                    have q87 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨39700378362844824982467, 0, 2083324999999⟩) rfl
                                    have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨39700378362844824982467, 0, 2083324999999⟩) (⟨39700378362844824982467, 0, 2083324999999⟩) q17 rfl
                                    have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨39700378362844824982467, 0, 2083324999999⟩) (⟨0, 2291021528217972, 83332⟩) q82 rfl
                                    have q90 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q88 q89 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q91 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q86 q87 q90
                                    let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 15 RankCircuits.Cash.Proof.eps)
                                    have q93 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q92
                                    let q94 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                    have q95 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q94
                                    let q96 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q92) 1 RankCircuits.Cash.Proof.eps
                                    have q97 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q96 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q98 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q96 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    let q99 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q94) 1 RankCircuits.Cash.Proof.eps
                                    let q100 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q99
                                    have q101 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q98 (@RankCircuits.Cash.Proof.azr ℝ q5 q100)
                                    have q102 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q93 q95 q49 q97 q101
                                    have q103 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q102)
                                    have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q99) (@Eq.refl Bool true)
                                    have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q96) (@Eq.refl Bool true)
                                    let q106 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q99
                                    let q107 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q96
                                    have q108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q104 q105 (@RankCircuits.Cash.Proof.aj ℝ q5 q106 q107)
                                    have q109 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                    have q110 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                    have q111 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q112 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q110 q111
                                    have q113 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q77 q112)
                                    have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q115 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                    have q116 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q110 q114 q115
                                    have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q17 rfl
                                    have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q82 rfl
                                    have q119 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q117 q118 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q120 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q109 q119 (RankCircuits.Cash.L.negD _ _ 1 q116 q113)
                                    have q121 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                    have q123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q121 q122 q115
                                    have q124 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                      (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                      (RankCircuits.Cash.L.negD _ _ _ q123 q120)
                                    have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨39700378362844824982467, 0, 2083324999999⟩) (⟨0, 39700378362844824982467, 2083324999999⟩) q17 rfl
                                    have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨39700378362844824982467, 0, 2083324999999⟩) (⟨2291021561270426, 0, 83332⟩) q82 rfl
                                    have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q125 q126 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q128 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q124 q87 q127
                                    have q129 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q103 q108) q128 (@RankCircuits.Cash.Proof.left0 ℝ _ q106 q107 _ _ _
                                      (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q106 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q106 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q107))
                                    have q130 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨39700378362844824982467, 0, 2083324999999⟩) (⟨0, 39700378362844824982467, 2083324999999⟩) rfl
                                    have q131 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 2291021528217972, 83332⟩) (⟨2291021561270426, 0, 83332⟩) (⟨33052454, 0, 83332⟩) rfl
                                    have q132 := @RankCircuits.Cash.Proof.aj ℝ q5 q106 (RankCircuits.Cash.Proof.leaf ⟨33052454, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q133 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q131 q132
                                    let q134 := RankCircuits.Cash.Proof.node q106 (RankCircuits.Cash.Proof.leaf ⟨33052454, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q135 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q130 q133 (@RankCircuits.Cash.Proof.azl ℝ q5 q134)
                                    have q136 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q135 (@RankCircuits.Cash.Proof.aj ℝ q5 q134 q107)
                                    have q137 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q91 q129 q136
                                    let q139 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps)
                                    let q140 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q139) 1 RankCircuits.Cash.Proof.eps
                                    let q141 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q140
                                    let q142 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q26) 1 RankCircuits.Cash.Proof.eps
                                    let q143 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                    let q144 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q143
                                    let q145 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q144) 1 RankCircuits.Cash.Proof.eps
                                    let q146 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q145
                                    let q147 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q141 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q142)) q146
                                    have q148 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q26
                                    have q149 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q144
                                    have q150 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q139
                                    let q151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q142
                                    let q152 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q145
                                    have q153 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q145 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q142 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q155 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q154 (@RankCircuits.Cash.Proof.azr ℝ q5 q141)
                                    have q156 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q155 q153 (@RankCircuits.Cash.Proof.azr ℝ q5 q141)
                                    have q157 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q148 q149 q150 q39 (@RankCircuits.Cash.Proof.aj ℝ q5 q151 q152) q156
                                    have q160 := fun (q158 : RankCircuits.Cash.L.D q139 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q39 _ 1 _ (RankCircuits.Cash.L.refute _ _ q30) (RankCircuits.Cash.L.packD _ _ q28) q158 rfl
                                    have q161 := @RankCircuits.Cash.L.weaken ℝ _ q139 1 3 rfl (RankCircuits.Cash.L.refute _ _ q160)
                                    have q163 := fun (q138 : RankCircuits.Cash.L.D q147 3) => RankCircuits.Cash.L.orClash _ _ _ _ q157 q161 q138
                                    have q164 := @RankCircuits.Cash.L.unpackD ℝ q5 q147 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q163)
                                    have q165 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q145) rfl
                                    have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q140) (@Eq.refl Bool true)
                                    have q167 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q142) rfl
                                    let q168 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q140
                                    let q169 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q142
                                    have q170 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q166 q167 (@RankCircuits.Cash.Proof.aj ℝ q5 q168 q169)
                                    have q171 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q168 q169) (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q145)
                                    have q172 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q165 q171
                                    have q173 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q145 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q174 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q145 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q175 := @RankCircuits.Cash.Proof.left1 ℝ _ q151 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q145) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q145) RankCircuits.Cash.Proof.z q151 q174
                                      (@RankCircuits.Cash.Proof.azr ℝ q5 q151)
                                    have q176 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q149 q148 q27 q173 q175
                                    have q177 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q176)
                                    have q178 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q142) rfl
                                    have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q145) rfl
                                    have q180 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q178 q179 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q181 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q145 (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨16, 0, 0⟩) rfl
                                    have q182 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q142 (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                    let q183 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q142
                                    have q184 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q182 (@RankCircuits.Cash.Proof.aj ℝ q5 q168 q183)
                                    let q185 := RankCircuits.Cash.Proof.node q168 q183
                                    have q186 := @RankCircuits.Cash.Proof.aj ℝ q5 q185 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q145)
                                    have q187 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q184 q181 q186
                                    have q188 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q164 q172) (RankCircuits.Cash.Proof.heqMul _ _ _ q177 q180) q187
                                    let q190 := RankCircuits.Cash.Proof.node q100 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    let q191 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                    let q192 := RankCircuits.Cash.Proof.node q190 q191
                                    have q193 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                                    have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q17 rfl
                                    have q195 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q196 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q77 q77 q193 q193 q194 q195
                                    have q197 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q100
                                    have q198 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q199 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q200 := @RankCircuits.Cash.Proof.both ℝ _ q106 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q100 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q198 q199 q115
                                    have q201 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q200 (@RankCircuits.Cash.Proof.azl ℝ q5 q9)
                                    have q202 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q196 q95 q14 q51 q197 q201
                                    let q206 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 14 RankCircuits.Cash.Proof.eps)
                                    let q208 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 7 RankCircuits.Cash.Proof.eps)
                                    let q210 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 6 RankCircuits.Cash.Proof.eps)
                                    have q212 := fun (q209 : RankCircuits.Cash.L.D q210 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _ (RankCircuits.Cash.L.refute _ _ q160) (RankCircuits.Cash.L.refute _ _ q160) q209 rfl
                                    have q214 := fun (q207 : RankCircuits.Cash.L.D q208 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q43 _ 1 _ (RankCircuits.Cash.L.refute _ _ q212) (RankCircuits.Cash.L.packD _ _ q28) q207 rfl
                                    have q216 := fun (q205 : RankCircuits.Cash.L.D q206 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q45 _ _ _ (RankCircuits.Cash.L.refute _ _ q214) (RankCircuits.Cash.L.refute _ _ q214) q205 rfl
                                    have q218 := fun (q204 : RankCircuits.Cash.L.D q92 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q47 _ 1 _ (RankCircuits.Cash.L.refute _ _ q216) (RankCircuits.Cash.L.packD _ _ q28) q204 rfl
                                    have q220 := fun (q203 : RankCircuits.Cash.L.D q94 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _ (RankCircuits.Cash.L.refute _ _ q218) (RankCircuits.Cash.L.refute _ _ q218) q203 rfl
                                    have q221 := @RankCircuits.Cash.L.weaken ℝ _ q94 1 3 rfl (RankCircuits.Cash.L.refute _ _ q220)
                                    have q222 := RankCircuits.Cash.L.posScaleD _ _ _ _ q37 q63 q221
                                    have q223 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q224 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q225 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                    have q226 := @RankCircuits.Cash.Proof.both ℝ _ q100 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q106 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q224 q225 q115
                                    have q227 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q226 q223 q115
                                    have q229 := fun (q189 : RankCircuits.Cash.L.D q192 3) => RankCircuits.Cash.L.orClash _ _ _ _ q202 q222 (RankCircuits.Cash.L.negD _ _ _ q227 q189)
                                    have q230 := @RankCircuits.Cash.L.unpackD ℝ q5 q192 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q229)
                                    let q232 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q96
                                    let q233 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q206) 1 RankCircuits.Cash.Proof.eps
                                    let q234 := RankCircuits.Cash.Proof.node q232 (RankCircuits.Cash.Proof.node q146 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q233))
                                    have q235 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q206
                                    let q236 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q233
                                    have q237 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q233 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q238 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q153 q237 q115
                                    have q239 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q238 (@RankCircuits.Cash.Proof.azr ℝ q5 q232)
                                    have q240 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q235 q149 q93 q47 (@RankCircuits.Cash.Proof.ajs ℝ q5 q236 q152) q239
                                    have q241 := @RankCircuits.Cash.L.weaken ℝ _ q92 1 3 rfl (RankCircuits.Cash.L.refute _ _ q218)
                                    have q243 := fun (q231 : RankCircuits.Cash.L.D q234 3) => RankCircuits.Cash.L.orClash _ _ _ _ q240 q241 q231
                                    have q244 := @RankCircuits.Cash.L.unpackD ℝ q5 q234 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q243)
                                    have q245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q96) rfl
                                    have q246 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q145) rfl
                                    have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q233) rfl
                                    have q248 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q246 q247 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q249 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q96
                                    let q250 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q233
                                    have q251 := @RankCircuits.Cash.Proof.aj ℝ q5 q249 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q145) q250)
                                    have q252 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q245 q248 q251
                                    let q254 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q208) 1 RankCircuits.Cash.Proof.eps
                                    let q255 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q254
                                    let q256 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q210) 1 RankCircuits.Cash.Proof.eps
                                    let q257 := RankCircuits.Cash.Proof.node q255 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q256) q146)
                                    have q258 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q210
                                    have q259 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q208
                                    let q260 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q256
                                    have q261 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q256 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q262 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q261 q153 q115
                                    have q263 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q262 (@RankCircuits.Cash.Proof.azr ℝ q5 q255)
                                    have q264 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q258 q149 q259 q43 (@RankCircuits.Cash.Proof.aj ℝ q5 q260 q152) q263
                                    have q265 := @RankCircuits.Cash.L.weaken ℝ _ q208 1 3 rfl (RankCircuits.Cash.L.refute _ _ q214)
                                    have q267 := fun (q253 : RankCircuits.Cash.L.D q257 3) => RankCircuits.Cash.L.orClash _ _ _ _ q264 q265 q253
                                    have q268 := @RankCircuits.Cash.L.unpackD ℝ q5 q257 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q267)
                                    have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q254) (@Eq.refl Bool true)
                                    have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q256) rfl
                                    have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q145) rfl
                                    have q272 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q270 q271 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q273 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q254
                                    let q274 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q256
                                    have q275 := @RankCircuits.Cash.Proof.aj ℝ q5 q273 (RankCircuits.Cash.Proof.node q274 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q145))
                                    have q276 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q269 q272 q275
                                    have q277 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q145 (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                    let q278 := RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ q145
                                    have q279 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q277 (@RankCircuits.Cash.Proof.aj ℝ q5 q278 q250)
                                    let q280 := RankCircuits.Cash.Proof.node q278 q250
                                    have q281 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q279 (@RankCircuits.Cash.Proof.aj ℝ q5 q274 q280)
                                    let q282 := RankCircuits.Cash.Proof.node q249 q273
                                    have q283 := @RankCircuits.Cash.Proof.aj ℝ q5 q282 (RankCircuits.Cash.Proof.node q274 q280)
                                    have q284 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q249 q273) q281 q283
                                    have q285 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q244 q252) (RankCircuits.Cash.Proof.heqMul _ _ _ q268 q276) q284
                                    have q286 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ q230 q285 (@RankCircuits.Cash.Proof.right0 ℝ _ q282 _ q192 _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q190 q191 q282 _ _
                                      (@RankCircuits.Cash.Proof.aj ℝ _ q191 q282) (@RankCircuits.Cash.Proof.aj ℝ _ q190 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    let q287 := RankCircuits.Cash.Proof.node q191 q282
                                    let q288 := RankCircuits.Cash.Proof.node q185 q287
                                    have q289 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q185 q287) (@RankCircuits.Cash.Proof.aj ℝ q5 q190 q288)
                                    have q290 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q145 (⟨16, 0, 0⟩) (⟨6, 0, 0⟩) (⟨22, 0, 0⟩) rfl
                                    let q291 := RankCircuits.Cash.Proof.leaf ⟨22, 0, 0⟩ q145
                                    have q292 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q290 (@RankCircuits.Cash.Proof.aj ℝ q5 q291 q250)
                                    let q293 := RankCircuits.Cash.Proof.node q291 q250
                                    have q294 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q292 (@RankCircuits.Cash.Proof.aj ℝ q5 q274 q293)
                                    let q295 := RankCircuits.Cash.Proof.node q274 q293
                                    have q296 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q190 q288) q295
                                    have q297 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q289 q294 q296
                                    have q298 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q188 q286 q297
                                    have q299 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q96 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                    have q300 := @RankCircuits.Cash.Proof.right0 ℝ _ q249 q273 q107 RankCircuits.Cash.Proof.z q273 q299 (@RankCircuits.Cash.Proof.azl ℝ q5 q273)
                                    let q301 := RankCircuits.Cash.Proof.node q191 q273
                                    have q302 := @RankCircuits.Cash.Proof.right1 ℝ _ q191 q282 q107 q273 q301 q300 (@RankCircuits.Cash.Proof.aj ℝ q5 q191 q273)
                                    have q303 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q302 (@RankCircuits.Cash.Proof.aj ℝ q5 q185 q301)
                                    have q304 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨33052454, 0, 83332⟩) (⟨2, 0, 0⟩) (⟨33219120, 0, 83332⟩) rfl
                                    have q305 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q198 q304 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                    let q306 := RankCircuits.Cash.Proof.node q185 q301
                                    have q307 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨33219120, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q306
                                    have q308 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q305 q303 q307
                                    have q309 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨33219120, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q306) q295
                                    have q310 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q308 q309
                                    have q311 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q137 q298 q310
                                    have q312 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
                                    have q313 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q140 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q314 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q140 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q315 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q140) q260 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q140) RankCircuits.Cash.Proof.z q260 q314
                                      (@RankCircuits.Cash.Proof.azl ℝ q5 q260)
                                    have q316 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q150 q258 q41 q313 q315
                                    have q317 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q256 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q318 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q314 q317 q115
                                    have q319 := RankCircuits.Cash.L.negD _ _ 4 q318 (RankCircuits.Cash.L.packD _ _ q316)
                                    have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q140) rfl
                                    have q321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q256) rfl
                                    let q322 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q256
                                    have q323 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q320 q321 (@RankCircuits.Cash.Proof.aj ℝ q5 q141 q322)
                                    have q324 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q312 q323 q319
                                    have q325 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q141 q322) RankCircuits.Cash.Proof.Kind.eq q324
                                    have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q140) rfl
                                    have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q256) rfl
                                    let q328 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q140
                                    let q329 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q256
                                    have q330 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q326 q327 (@RankCircuits.Cash.Proof.aj ℝ q5 q328 q329)
                                    let q332 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q20) 1 RankCircuits.Cash.Proof.eps
                                    let q333 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q332
                                    let q334 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q23) 1 RankCircuits.Cash.Proof.eps
                                    let q335 := RankCircuits.Cash.Proof.node q333 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q334) q146)
                                    have q336 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q23
                                    have q337 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q20
                                    let q338 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q334
                                    have q339 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q334 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q340 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q339 q153 q115
                                    have q341 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q340 (@RankCircuits.Cash.Proof.azr ℝ q5 q333)
                                    have q342 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q336 q149 q337 q21 (@RankCircuits.Cash.Proof.aj ℝ q5 q338 q152) q341
                                    have q343 := @RankCircuits.Cash.L.weaken ℝ _ q20 1 3 rfl (RankCircuits.Cash.L.refute _ _ q34)
                                    have q345 := fun (q331 : RankCircuits.Cash.L.D q335 3) => RankCircuits.Cash.L.orClash _ _ _ _ q342 q343 q331
                                    have q346 := @RankCircuits.Cash.L.unpackD ℝ q5 q335 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q345)
                                    have q347 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q332) (@Eq.refl Bool true)
                                    have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q334) rfl
                                    have q349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q145) rfl
                                    have q350 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q348 q349 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q351 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q332) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q334) (RankCircuits.Cash.Proof.leaf
                                      ⟨0, 2, 0⟩ q145))
                                    have q352 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q347 q350 q351
                                    have q353 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q332 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q332 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q355 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q332) q70 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q332) RankCircuits.Cash.Proof.z q70 q354
                                      (@RankCircuits.Cash.Proof.azl ℝ q5 q70)
                                    have q356 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q337 q15 q18 q353 q355
                                    have q357 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q358 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q354 q357 q115
                                    have q359 := RankCircuits.Cash.L.negD _ _ 4 q358 (RankCircuits.Cash.L.packD _ _ q356)
                                    have q360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q332) rfl
                                    have q361 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q12) rfl
                                    let q362 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q12
                                    have q363 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q360 q361 (@RankCircuits.Cash.Proof.aj ℝ q5 q333 q362)
                                    have q364 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q312 q363 q359
                                    have q365 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q333 q362) RankCircuits.Cash.Proof.Kind.eq q364
                                    have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q332) rfl
                                    have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q12) rfl
                                    have q368 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q332) q70
                                    have q369 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q366 q367 q368
                                    have q370 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q346 q352) (RankCircuits.Cash.Proof.heqMul _ _ _ q365 q369) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ q70 _
                                      (@RankCircuits.Cash.Proof.right0 ℝ _ _ q70 _ _ q70 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q332 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ q5 q70)) (@RankCircuits.Cash.Proof.aj ℝ _ q70 _))
                                    have q371 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q325 q330) q370 (@RankCircuits.Cash.Proof.left1 ℝ _ q328 q329 _ _ _
                                      (@RankCircuits.Cash.Proof.right0 ℝ _ q70 _ q329 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q329 q70) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q328 _))
                                    have q372 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q142 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q373 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q142 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q374 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q142) q338 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q142) RankCircuits.Cash.Proof.z q338 q373
                                      (@RankCircuits.Cash.Proof.azl ℝ q5 q338)
                                    have q375 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q148 q336 q24 q372 q374
                                    have q376 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q334 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q377 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q373 q376 q115
                                    have q378 := RankCircuits.Cash.L.negD _ _ 4 q377 (RankCircuits.Cash.L.packD _ _ q375)
                                    have q379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q142) rfl
                                    have q380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q334) rfl
                                    have q381 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q379 q380 (@RankCircuits.Cash.Proof.aj ℝ _ q151 _)
                                    have q382 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q312 q381 q378
                                    have q383 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q151 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q334)) RankCircuits.Cash.Proof.Kind.eq q382
                                    have q384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q334) rfl
                                    have q385 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q178 q384 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q386 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 193492⟩) rfl
                                    have q387 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                    have q388 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl
                                    have q389 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    have q390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q389 rfl
                                    have q391 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    have q392 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q391 rfl
                                    have q393 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
                                    have q394 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q395 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q393 q394
                                    have q396 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q77 q387 q193 q388 q390 q392 q395 (@Eq.refl Bool true)
                                    have q397 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨83333, 0, 0⟩) (⟨0, 83333, 0⟩) rfl
                                    have q398 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q393 q397 q115
                                    have q399 := RankCircuits.Cash.L.negD _ _ 1 q398 (RankCircuits.Cash.L.packD _ _ q396)
                                    have q400 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 193492⟩) (⟨1, 0, 0⟩) q82 rfl
                                    have q401 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                    have q402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193492⟩) (⟨0, 83333, 193492⟩) q401 rfl
                                    have q403 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q400 q402 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q404 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q386 q403 q399
                                    have q405 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 83333, 193492⟩) (⟨83333, 0, 193492⟩) rfl
                                    have q406 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q114 q405 q115
                                    have q407 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 193492⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q406 q404)
                                    have q408 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨23219160, 0, 83332⟩) rfl
                                    have q409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨23219160, 0, 83332⟩) (⟨0, 23219160, 83332⟩) q82 rfl
                                    have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 193492⟩) (⟨23219160, 0, 83332⟩) (⟨120, 0, 0⟩) q401 rfl
                                    have q411 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q409 q410 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q412 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q407 q408 q411
                                    have q414 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
                                    have q415 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨125, 0, 0⟩) rfl
                                    have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨125, 0, 0⟩) (⟨15625, 0, 0⟩) q17 rfl
                                    have q417 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                    have q418 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨25, 0, 0⟩) rfl
                                    have q419 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) q17 rfl
                                    have q420 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                    have q421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) q17 rfl
                                    have q422 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q423 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q387 q387 q388 q388 q421 q422
                                    have q424 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q423 q387 q418 q388 q419 q420
                                    have q425 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q424 q424 q415 q415 q416 q417
                                    have q426 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl
                                    have q427 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨15625, 0, 0⟩) rfl
                                    have q428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q17 rfl
                                    have q429 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl
                                    have q430 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q17 rfl
                                    have q431 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                    have q432 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q17 rfl
                                    have q433 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                    have q434 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q196 q77 q37 q193 q432 q433
                                    have q435 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q434 q434 q429 q429 q430 q431
                                    have q436 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                    have q437 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q435 q425 q426 q427 q428 q436
                                    have q438 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999⟩) rfl
                                    have q439 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
                                    have q440 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                    have q441 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                    have q442 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                    have q443 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q441 q442 q115
                                    have q444 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q414 q437 q438 q439 q440 q443
                                    have q445 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                    have q446 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q144 (RankCircuits.Cash.Proof.leaf
                                      ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q144 q445 (@RankCircuits.Cash.Proof.azl ℝ q5 q144)
                                    have q447 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q17 rfl
                                    have q448 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                    have q449 := RankCircuits.Cash.L.posScaleD _ _ _ _ q438 q447 q448
                                    have q450 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                    have q451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q17 rfl
                                    have q452 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 1000000) q451
                                    have q453 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q452 q447
                                    have q454 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 1000000) q453
                                    have q455 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q143 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q456 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q455
                                    have q457 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q143)
                                    have q458 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q454 q456 q457
                                    have q459 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q458 (And.right (ssmall e))
                                    have q460 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q143) rfl
                                    have q461 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q440 q460 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    have q462 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q439 q461 (RankCircuits.Cash.L.packD _ _ q459)
                                    have q463 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q143 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                    have q464 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q121 q463 q115
                                    have q465 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q17 rfl
                                    have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q143) rfl
                                    have q467 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q144
                                    have q468 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q465 q466 q467
                                    have q469 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q438 q468 (RankCircuits.Cash.L.negD _ _ _ q464 q462)
                                    have q470 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨6, 0, 0⟩) rfl
                                    have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q82 rfl
                                    have q472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q401 rfl
                                    have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q145) rfl
                                    have q474 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q472 q473 (@RankCircuits.Cash.Proof.aj ℝ _ _ q152)
                                    have q475 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q152)
                                    have q476 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q471 q474 q475
                                    have q478 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                    have q479 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                    have q480 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q152 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q152 q479 (@RankCircuits.Cash.Proof.azl ℝ q5 q152)
                                    have q481 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q478 q480 (@RankCircuits.Cash.Proof.azl ℝ q5 q152)
                                    have q483 := fun (q413 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q145))) 1) =>
                                      have q477 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q470 q476 q413 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q149 q444 q446 q481 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q28) q449 q469 q477
                                                                                                                (@Eq.refl Bool true) :)
                                    have q484 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q485 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q145 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                                    have q486 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q484 q485 q115
                                    have q487 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q114 q486 q115
                                    have q488 := RankCircuits.Cash.L.negD _ _ _ q487 (RankCircuits.Cash.L.refute _ _ q483)
                                    have q489 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q145))) RankCircuits.Cash.Proof.Kind.ge q488
                                    have q490 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨120, 0, 0⟩) rfl
                                    have q491 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨120, 0, 0⟩) (⟨0, 120, 0⟩) q82 rfl
                                    have q492 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨120, 0, 0⟩) (⟨0, 120, 0⟩) q401 rfl
                                    have q493 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨120, 0, 0⟩) (⟨0, 20, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q145) rfl
                                    have q494 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q492 q493 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                    let q495 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q145
                                    have q496 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q495)
                                    have q497 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q491 q494 q496
                                    have q498 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q489 q490 q497
                                    have q499 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨0, 23219160, 83332⟩) (⟨0, 120, 0⟩) (⟨0, 33219120, 83332⟩) rfl
                                    have q500 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨120, 0, 0⟩) (⟨0, 120, 0⟩) rfl
                                    have q501 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q495 (RankCircuits.Cash.Proof.leaf ⟨120, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q495 q500 (@RankCircuits.Cash.Proof.azl ℝ q5 q495)
                                    have q502 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 33219120, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q495
                                    have q503 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q499 q501 q502
                                    have q504 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q412 q498 q503
                                    have q505 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q254 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q506 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q254 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q507 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q254) q236 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q254) RankCircuits.Cash.Proof.z q236 q506
                                      (@RankCircuits.Cash.Proof.azl ℝ q5 q236)
                                    have q508 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q259 q235 q45 q505 q507
                                    have q509 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q233 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q510 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q506 q509 q115
                                    have q511 := RankCircuits.Cash.L.negD _ _ 4 q510 (RankCircuits.Cash.L.packD _ _ q508)
                                    have q512 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q254) rfl
                                    have q513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q233) rfl
                                    let q514 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q233
                                    have q515 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q512 q513 (@RankCircuits.Cash.Proof.aj ℝ q5 q255 q514)
                                    have q516 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q312 q515 q511
                                    have q517 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q255 q514) RankCircuits.Cash.Proof.Kind.eq q516
                                    have q518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q254) rfl
                                    have q519 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q233) rfl
                                    let q520 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q254
                                    let q521 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q233
                                    have q522 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q518 q519 (@RankCircuits.Cash.Proof.aj ℝ q5 q520 q521)
                                    have q523 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q504 (RankCircuits.Cash.Proof.heqMul _ _ _ q517 q522) (@RankCircuits.Cash.Proof.both ℝ _ _ q495 q520 q521 _ _ _
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ q520) (@RankCircuits.Cash.Proof.aj ℝ _ q495 q521) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q524 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q383 q385) q523 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                      (@RankCircuits.Cash.Proof.right1 ℝ _ _ q520 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q520) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                    have q525 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q334 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                    have q526 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q145 (⟨0, 2, 0⟩) (⟨0, 20, 0⟩) (⟨0, 22, 0⟩) rfl
                                    let q527 := RankCircuits.Cash.Proof.leaf ⟨0, 22, 0⟩ q145
                                    have q528 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q526 (@RankCircuits.Cash.Proof.aj ℝ q5 q527 q521)
                                    let q529 := RankCircuits.Cash.Proof.node q527 q521
                                    have q530 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q525 q528 (@RankCircuits.Cash.Proof.azl ℝ q5 q529)
                                    let q531 := RankCircuits.Cash.Proof.node q329 q70
                                    have q532 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q530 (@RankCircuits.Cash.Proof.aj ℝ q5 q531 q529)
                                    let q533 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q142
                                    let q534 := RankCircuits.Cash.Proof.node q328 q533
                                    have q535 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q328 q533) (@RankCircuits.Cash.Proof.aj ℝ q5 q534 q520)
                                    let q536 := RankCircuits.Cash.Proof.node q534 q520
                                    have q537 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 33219120, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q536
                                    have q538 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q535 q537
                                    have q539 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 33219120, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q536) (RankCircuits.Cash.Proof.node q531 q529)
                                    have q540 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q538 q532 q539
                                    have q541 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q371 q524 q540
                                    have q542 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                      (⟨33219120, 0, 83332⟩) (⟨0, 33219120, 83332⟩) rfl
                                    have q543 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q140 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                    have q544 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q142 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                    have q545 := @RankCircuits.Cash.Proof.both ℝ _ q168 q183 q328 q533 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q543 q544 q115
                                    have q546 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q254 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                    have q547 := @RankCircuits.Cash.Proof.left1 ℝ _ q191 q273 q520 RankCircuits.Cash.Proof.z q191 q546 (@RankCircuits.Cash.Proof.azr ℝ q5 q191)
                                    have q548 := @RankCircuits.Cash.Proof.both ℝ _ q185 q301 q534 q520 RankCircuits.Cash.Proof.z q191 q191 q545 q547 (@RankCircuits.Cash.Proof.azl ℝ q5 q191)
                                    have q549 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨33219120, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q306 (RankCircuits.Cash.Proof.leaf ⟨0, 33219120, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q536 RankCircuits.Cash.Proof.z q191 q191 q542 q548 (@RankCircuits.Cash.Proof.azl ℝ q5 q191)
                                    have q550 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q256 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                    have q551 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q550 (@RankCircuits.Cash.Proof.azl ℝ q5 q70)
                                    have q552 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q145 (⟨22, 0, 0⟩) (⟨0, 22, 0⟩) rfl
                                    have q553 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q233 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                    have q554 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q552 q553 q115
                                    have q555 := @RankCircuits.Cash.Proof.both ℝ _ q274 q293 q531 q529 q70 RankCircuits.Cash.Proof.z q70 q551 q554 (@RankCircuits.Cash.Proof.azr ℝ q5 q70)
                                    have q556 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨33219120, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                      (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q306) q295 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 33219120, 83332⟩
                                      (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q536)
                                      (RankCircuits.Cash.Proof.node q531 q529) q191 q70 (RankCircuits.Cash.Proof.node q191 q70) q549 q555 (@RankCircuits.Cash.Proof.aj ℝ q5 q191 q70)
                                    have q557 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q311 q541 q556
                                    have q559 := fun (q1 : (¬4 * q3 ^ 30 ≤ q3 ^ 10 :)) => have q58 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q57 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                      have q62 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q38 q61 (RankCircuits.Cash.L.packD _ _ q58) :); have q66 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q37 q65 q62 :); have q74 := (fun
                                      (q4 : RankCircuits.Cash.L.D q13 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 q15 q68 q71 _ _ _ _ q72 (RankCircuits.Cash.L.refute _ _ q36) q66 q4 (@Eq.refl Bool true) :);
                                      have q75 := (@RankCircuits.Cash.L.unpackD ℝ q5 q13 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q74) :);
                                      have q558 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q75 q557 (@RankCircuits.Cash.Proof.both ℝ _ q9 _ q191 q70 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q8 _ _
                                      (@Eq.refl Bool true)) q69 q115) :); (RankCircuits.Cash.Proof.hfalse q558 :)
                                    exact Classical.byContradiction q559)
  linarith only [a,b,mul_nonneg (show 0 ≤ q e by unfold q; positivity) (pow_nonneg e.s_pos.le 30)]

/-- Activation certificate by summing tile contributions. -/
theorem good : Good e T.fuel Z where
  range := T.range_problem
  act := by
    refine ⟨T.cert, T.valid, ?_⟩
    have ln : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc
      _ ≤ ((1-10^4*q e)*(1-e.s^30)^2) * l e * (source e).mass * Real.log 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right losses.2 (Nat.cast_nonneg _)) (source e).mass_pos.le) ln
      _ = (1-10^4*q e) * Real.log 2 * (((1-e.s^30)^2*l e) * (source e).mass) := by ring
      _ ≤ _ := by
        change _ ≤ (1-10^4*q e) * Real.log 2 * ∑ᶠ k, (T.B k).claim
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg losses.1 ln)
        refine (mul_le_mul_of_nonneg_left T.tiles_lower (by positivity)).trans ?_
        rw [Finset.mul_sum, finsum_eq_sum_of_fintype]
        exact Finset.sum_le_sum fun k _ => T.claim k

end Target

theorem exists_good (Z) (T : Target e Z) : ∃ Y, Good e Y Z := ⟨_, T.good⟩

end Huge
end OAI.NumberTheory.EllipticRank.Apex
