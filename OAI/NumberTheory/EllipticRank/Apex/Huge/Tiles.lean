-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Huge.API
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Knot

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

def t := e.s⁻¹ ^ 100

theorem t_pos : 0 < t e := pow_pos (inv_pos.mpr e.s_pos) _

theorem double_pos : 0 < 2 * U e := mul_pos zero_lt_two (U_pos e)

theorem ssmall : 0 < e.s ∧ e.s ≤ 1/1000000 := ⟨e.s_pos,e.s_small⟩

theorem dim_le : (dim (I e) : ℝ) + 1 ≤ e.s⁻¹ := by
  simp [dim, I, Axis, Tag]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast e.d
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
   let q4 := e.s
   let q5 := q4⁻¹
   let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q7 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 7⟩) rfl
   let q8 := RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps
   have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q8) rfl
   have q10 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) q10 rfl
   let q12 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q12) rfl
   have q14 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q11 q13 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q15 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q12)
   let q16 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q8
   have q17 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q14 q9 (@RankCircuits.Cash.Proof.aj ℝ q6 q15 q16)
   have q18 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) (@RankCircuits.Cash.Proof.normNat ℝ q6 6) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q19 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) rfl
   let q20 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   have q21 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨7, 0, 0⟩ RankCircuits.Cash.Proof.eps) q20
   have q22 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q18 (@RankCircuits.Cash.Proof.normOne ℝ q6) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q19 q21)
   have q23 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) rfl
   have q24 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ RankCircuits.Cash.Proof.eps) q20
   have q25 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨7, 0, 0⟩ RankCircuits.Cash.Proof.eps) q20 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨8, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ RankCircuits.Cash.Proof.eps) q20) q23 q24
   have q26 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q22 (@RankCircuits.Cash.Proof.normOne ℝ q6) q25
   have q27 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5) q27
   have q29 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ RankCircuits.Cash.Proof.eps) q20) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
   have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q26 q28 q29
   let q35 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   let q36 := RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps
   let q37 := RankCircuits.Cash.Proof.pre q4 1 (RankCircuits.Cash.Proof.pre q5 1 q36)
   let q38 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q37
   let q39 := RankCircuits.Cash.Proof.node q35 q38
   have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q8) rfl
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q4 q8 q36 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q5 _ q36 q36 1 (@RankCircuits.Cash.Proof.epsL ℝ _ q36))) rfl
   have q42 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q40 q41 (@RankCircuits.Cash.Proof.aj ℝ q6 q35 q38)
   have q44 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q6 q4)
   have q46 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
   have q47 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q46
   have q48 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q4 q4 _ q35 (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) (@RankCircuits.Cash.Proof.normAtom ℝ _ q4)
     (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5)) q47 (@RankCircuits.Cash.Proof.azr ℝ q6 q35)
   have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q54 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q53
   have q55 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps))
   have q56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q54 q55
   have q58 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ q6) q46) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
   have q59 := RankCircuits.Cash.L.negD _ _ 1 q53 (RankCircuits.Cash.L.packD _ _ q58)
   have q61 := fun (q52 : q4 ≤ 0) => have q57 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q56 q52 :); have q60 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q57) q59 :);
     (RankCircuits.Cash.L.botD _ q60 :)
   have q62 := fun (q43 : RankCircuits.Cash.L.D q35 6) => have q51 := (fun (q45 : 0 < q4⁻¹) => have q49 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q48 q45 :); have q50 := (RankCircuits.Cash.L.intersect _ 1 _
     (RankCircuits.Cash.L.packD _ _ q49) q43 :); (RankCircuits.Cash.L.botD _ q50 :) :); (Or.elim (And.left (And.right q44)) q51 q61 :)
   have q63 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2)
   have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q10) rfl
   have q65 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q63 q64
   have q66 := RankCircuits.Cash.Proof.preR q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q36)
   have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
   have q68 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q65 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q67
   have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre q4 1 q36) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q70 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) (RankCircuits.Cash.Proof.normNeg _ _ _ q68 q69) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q71 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q70 (Env.Valid.s_hi (Dial.valid e))
   have q73 := fun (q34 : RankCircuits.Cash.L.D q39 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q42 _ 5 _ (RankCircuits.Cash.L.refute _ _ q62) (RankCircuits.Cash.L.packD _ _ q71) q34 rfl
   have q74 := @RankCircuits.Cash.L.unpackD ℝ q6 q39 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q73)
   have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q8) rfl
   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q37) (@Eq.refl Bool true)
   let q77 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q8
   let q78 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q37
   have q79 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q75 q76 (@RankCircuits.Cash.Proof.aj ℝ q6 q77 q78)
   have q80 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q74 q7 q79
   have q81 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999⟩) rfl
   have q82 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
   have q83 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 1000000) q82
   have q84 := @RankCircuits.Cash.Proof.ajs ℝ q6 q20 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps)
   have q85 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q83 q84
   have q86 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q85 (Dial.d_large e)
   have q87 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q89 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q87 q88 q46
   have q90 := RankCircuits.Cash.L.negD _ _ 5 q89 (RankCircuits.Cash.L.packD _ _ q86)
   have q91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q10 rfl
   have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q12) rfl
   have q93 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q91 q92 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q94 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q81 q93 q90
   have q95 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q96 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q12 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have q97 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q95 q96 q46
   have q98 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ q12)) RankCircuits.Cash.Proof.Kind.ge
     (RankCircuits.Cash.L.negD _ _ _ q97 q94)
   have q99 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨125000, 0, 0⟩) rfl
   have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125000, 0, 0⟩) (⟨0, 125000, 0⟩) q10 rfl
   have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨125000, 0, 0⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q12) rfl
   have q102 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q100 q101 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q103 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q98 q99 q102
   have q104 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q80 q103 (@RankCircuits.Cash.Proof.left0 ℝ _ q77 q78 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q77 _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q78))
   have q105 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
   have q106 := @RankCircuits.Cash.L.linkAtom ℝ q6 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q107 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q108 := @RankCircuits.Cash.Proof.azl ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q109 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q107 q108
   have q110 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q106 q109)
   have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q112 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q107 q111 q46
   have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q10 rfl
   have q114 := @RankCircuits.Cash.Proof.epsR ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q114 rfl
   have q116 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q113 q115 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q117 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q105 q116 (RankCircuits.Cash.L.negD _ _ 1 q112 q110)
   have q118 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
     (⟨50000000, 0, 34657358⟩) rfl
   have q119 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q95 q118 q46
   have q120 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q119 q117)
   have q121 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨34657047083769, 0, 3⟩) rfl
   have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨34657047083769, 0, 3⟩) (⟨0, 34657047083769, 3⟩) q10 rfl
   have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨34657047083769, 0, 3⟩) (⟨12499887500000, 0, 0⟩) q114 rfl
   have q124 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q122 q123 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q125 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q120 q121 q124
   have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
   have q127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q12) rfl
   have q128 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q126 q127 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q12) rfl
   have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q10) rfl
   have q131 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q129 q130 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q132 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q12 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   let q133 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36
   have q134 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q133
   have q135 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q133) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q12)
   have q136 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q134 q132 q135
   have q137 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q128 q131 q136
   have q138 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q137)
   have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q12) rfl
   have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) q10 rfl
   have q141 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q36) rfl
   have q142 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q140 q141 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q143 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q36
   let q144 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q12
   have q145 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ RankCircuits.Cash.Proof.eps) q143) q144
   have q146 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q142 q139 q145
   have q147 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.L.unpackD _ _ q138) q7 q146
   have q148 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 34657047083769, 3⟩) (⟨1, 0, 7⟩) (⟨0, 69314094167537, 7⟩) rfl
   have q149 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 69314094167537, 7⟩ RankCircuits.Cash.Proof.eps) q143
   let q150 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 69314094167537, 7⟩ RankCircuits.Cash.Proof.eps) q143
   have q151 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ RankCircuits.Cash.Proof.eps) q143 (RankCircuits.Cash.Proof.leaf ⟨0, 34657047083769, 3⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
     ⟨0, 69314094167537, 7⟩ RankCircuits.Cash.Proof.eps) q150 q148 q149
   have q152 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q151 (@RankCircuits.Cash.Proof.aj ℝ q6 q150 q144)
   have q153 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q150 q144) (RankCircuits.Cash.Proof.leaf ⟨12499887500000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q154 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q152 q153
   have q155 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q125 q147 q154
   have q156 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 q12 (⟨1, 0, 7⟩) (⟨0, 1, 3⟩) (⟨0, 1, 7⟩) rfl
   have q157 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 125000, 0⟩) (⟨0, 69314094167537, 7⟩) (⟨0, 69314095167537, 7⟩) rfl
   have q158 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 69314095167537, 7⟩ RankCircuits.Cash.Proof.eps) q143
   let q159 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 69314095167537, 7⟩ RankCircuits.Cash.Proof.eps) q143
   have q160 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 69314094167537, 7⟩ RankCircuits.Cash.Proof.eps) q143 (RankCircuits.Cash.Proof.leaf ⟨0, 125000, 0⟩ RankCircuits.Cash.Proof.eps)
     (RankCircuits.Cash.Proof.leaf ⟨0, 69314095167537, 7⟩ RankCircuits.Cash.Proof.eps) q159 q157 q158
   let q161 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q12
   have q162 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q160 q156 (@RankCircuits.Cash.Proof.aj ℝ q6 q159 q161)
   have q163 := @RankCircuits.Cash.Proof.ajs ℝ q6 q77 (RankCircuits.Cash.Proof.leaf ⟨12499887500000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q164 := RankCircuits.Cash.Proof.node q159 q161
   let q165 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨12499887500000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q77
   have q166 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q162 q163 (@RankCircuits.Cash.Proof.aj ℝ q6 q164 q165)
   have q167 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node q164 q165) q78
   have q168 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q166 q167
   have q169 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q104 q155 q168
   let q171 := RankCircuits.Cash.Proof.node q133 q38
   have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q36) rfl
   have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q4 q8 q36 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q5 _ q36 q36 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q36))) rfl
   have q174 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q172 q173 (@RankCircuits.Cash.Proof.aj ℝ q6 q133 q38)
   let q176 := RankCircuits.Cash.Proof.pre q4 1 q8
   have q179 := RankCircuits.Cash.L.negD _ _ _ q53 (@RankCircuits.Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (RankCircuits.Cash.L.packD _ _ q58))
   have q181 := fun (q177 : q4 = 0) => have q178 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q56 q177 :); have q180 := (RankCircuits.Cash.L.intersect _ 4 3 (RankCircuits.Cash.L.packD _ _ q178) q179 :);
     (RankCircuits.Cash.L.botD _ q180 :)
   have q183 := RankCircuits.Cash.Proof.preL q4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q8)
   have q184 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q183 rfl
   have q185 := RankCircuits.Cash.Proof.invOther _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q5)
   have q186 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q4) q185 q184
   have q187 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q176 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q188 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q4 * q4⁻¹) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q176) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q176) q186 q187
   have q189 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) q188 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q194 := fun (q175 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q176)) 3) => have q192 := (fun
     (q182 : q4 * q4⁻¹ = 1) => have q190 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q189 q182 :); have q191 := (RankCircuits.Cash.L.intersect _ 4 _ (RankCircuits.Cash.L.packD _ _ q190) q175 :);
     (RankCircuits.Cash.L.botD _ q191 :) :); (Or.elim (And.right (And.right (And.right q44))) q181 q192 :)
   have q196 := fun (q170 : RankCircuits.Cash.L.D q171 3) => RankCircuits.Cash.L.Product.conflict _ _ _ q174 _ _ _ (RankCircuits.Cash.L.refute _ _ q194) (@RankCircuits.Cash.L.topD ℝ q6 q133) q170 rfl
   have q197 := @RankCircuits.Cash.L.unpackD ℝ q6 q171 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q196)
   have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q36) rfl
   have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q37) rfl
   have q200 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q36) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q37)
   have q201 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q198 q199 q200
   have q202 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
   have q203 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q204 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
   have q205 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q203 q204
   have q206 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q106 q205)
   have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q10 rfl
   have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q114 rfl
   have q209 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q207 q208 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q210 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q202 q209 q206
   have q211 := @RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q210
   have q212 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨69314095167529, 0, 7⟩) rfl
   have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨69314095167529, 0, 7⟩) (⟨69314095167529, 0, 7⟩) q10 rfl
   have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨69314095167529, 0, 7⟩) (⟨0, 12499887500000, 0⟩) q114 rfl
   have q215 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q213 q214 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q216 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q211 q212 q215
   have q217 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q197 q201) q216 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q218 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q161
   have q219 := @RankCircuits.Cash.Proof.aLeaf ℝ q6 RankCircuits.Cash.Proof.eps (⟨0, 69314095167537, 7⟩) (⟨69314095167529, 0, 7⟩) (⟨0, 1, 0⟩) rfl
   have q220 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q36 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q221 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
   have q222 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q219 q220 q221
   have q223 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q222 q218
   have q224 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨12499887500000, 0, 0⟩)
     (⟨0, 12499887500000, 0⟩) rfl
   have q225 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨12499887500000, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q77 (RankCircuits.Cash.Proof.leaf ⟨0, 12499887500000, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q77 q224 (@RankCircuits.Cash.Proof.azl ℝ q6 q77)
   let q226 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q161
   have q227 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q223 q225 (@RankCircuits.Cash.Proof.aj ℝ q6 q226 q77)
   have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q37 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q229 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.node q226 q77)
   have q230 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q227 q228 q229
   have q231 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q169 q217 q230
   have q232 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q233 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q12 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q234 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q95 q233 q46
   have q235 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q234 q232 q46
   have q237 := fun (q1 : ¬q2 + 6 + 1 + 1 ≤ q5) => have q31 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q30 (@RankCircuits.Cash.Proof.negLE ℝ _ _ q5 q1) :);
     have q32 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q7 q17 (RankCircuits.Cash.L.packD _ _ q31) :); have q33 := (@RankCircuits.Cash.L.unpackD ℝ q6 (RankCircuits.Cash.Proof.node q15 q16) RankCircuits.Cash.Proof.Kind.gt q32 :);
     have q236 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q33 q231 q235 :); (RankCircuits.Cash.Proof.hfalse q236 :)
   exact Classical.byContradiction q237)

set_option maxHeartbeats 4000000 in
theorem trim {n : ℕ} (hn : n ≤ dim (I e) + 1) :
    1 - e.s^30 ≤ (1 - e.s^40)^n := by
  refine le_trans (b := 1 + (n : ℝ)*(-e.s^40)) ?_
    (one_add_mul_le_pow (by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q3 := e.s
                             let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             let q6 := RankCircuits.Cash.Proof.pre q3 40 RankCircuits.Cash.Proof.eps
                             let q7 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6)) 1 RankCircuits.Cash.Proof.eps
                             let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                             let q9 := RankCircuits.Cash.Proof.node q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q10 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                             have q11 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                             have q12 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                             have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q12 rfl
                             have q14 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                             have q15 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q11 q13 (RankCircuits.Cash.L.packD _ _ q14)
                             have q16 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
                             have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                             have q18 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q17
                             have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q12) rfl
                             have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3))
                               (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 1 1 q12) rfl)) q19
                             have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q12) rfl
                             have q22 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q21
                             have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5 5 q12) rfl
                             have q24 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q22 q23
                             have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 10 10 q12) rfl
                             have q26 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q24 q25
                             have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 20 20 q12) rfl
                             have q28 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q26 q27
                             have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q31 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q28 q29) q30
                             have q32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q18 q31 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q35 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                             have q36 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q34 q29 q35
                             have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q12 rfl
                             have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q6) rfl
                             have q40 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q38 q39 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                             have q44 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q42 q43 q35
                             have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q12 rfl
                             have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q6) rfl
                             have q47 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q45 q46 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             let q52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 5 RankCircuits.Cash.Proof.eps)
                             have q53 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q52
                             have q54 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 10 RankCircuits.Cash.Proof.eps))
                             let q55 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q52) 1 RankCircuits.Cash.Proof.eps
                             have q56 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q55 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q57 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q55 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q58 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 10 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                             let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q58
                             have q60 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q57 (@RankCircuits.Cash.Proof.azr ℝ q5 q59)
                             have q61 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q53 q54 q23 q56 q60
                             have q62 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q61)
                             have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q58) (@Eq.refl Bool true)
                             have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q55) (@Eq.refl Bool true)
                             have q65 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q58) (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q55)
                             have q66 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q63 q64 q65
                             let q68 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                             let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68
                             let q70 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q69) 1 RankCircuits.Cash.Proof.eps
                             let q71 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q70
                             have q72 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q69
                             have q73 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
                             have q74 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl
                             have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q12 rfl
                             have q76 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                             have q77 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
                             have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q12 rfl
                             have q79 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                             have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q12 rfl
                             have q81 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q82 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q10 q10 q11 q11 q80 q81
                             have q83 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q82 q10 q77 q11 q78 q79
                             have q84 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q83 q83 q74 q74 q75 q76
                             have q85 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                             have q86 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl
                             have q87 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨15625, 0, 0⟩) rfl
                             have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q12 rfl
                             have q89 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q84 q85 q86 q87 q88 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q90 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999⟩) rfl
                             have q91 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
                             have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                             have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                             have q94 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q95 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q93 q94 q35
                             have q96 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q73 q89 q90 q91 q92 q95
                             have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                             have q98 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q69 (RankCircuits.Cash.Proof.leaf
                               ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q69 q97 (@RankCircuits.Cash.Proof.azl ℝ q5 q69)
                             have q99 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q35
                             have q100 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q99 (@RankCircuits.Cash.Proof.azr ℝ q5 q69)
                             have q101 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q100 (And.left (ssmall e))
                             have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q12 rfl
                             have q103 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                             have q104 := RankCircuits.Cash.L.posScaleD _ _ _ _ q90 q102 q103
                             have q105 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                             have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q12 rfl
                             have q107 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 1000000) q106
                             have q108 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q107 q102
                             have q109 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 1000000) q108
                             have q110 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q111 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q110
                             have q112 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q68)
                             have q113 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q109 q111 q112
                             have q114 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q113 (And.right (ssmall e))
                             have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q68) rfl
                             have q116 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q115 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q117 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q91 q116 (RankCircuits.Cash.L.packD _ _ q114)
                             have q118 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q68 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                             have q119 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q42 q118 q35
                             have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q12 rfl
                             have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q68) rfl
                             have q122 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q69
                             have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q120 q121 q122
                             have q124 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q90 q123 (RankCircuits.Cash.L.negD _ _ _ q119 q117)
                             have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                             have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q127 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q125 q126 q35
                             have q128 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q127 (@RankCircuits.Cash.Proof.azr ℝ q5 q71)
                             have q130 := fun (q67 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q71 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                               (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                               (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q72 q96 q98 q128 1 _ _ _
                               (RankCircuits.Cash.L.packD _ _ q101) q104 q124 q67 (@Eq.refl Bool true)
                             have q131 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q132 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q131 q127 q35
                             have q133 := RankCircuits.Cash.L.negD _ _ _ q132 (RankCircuits.Cash.L.refute _ _ q130)
                             have q134 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q70) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩
                               (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                               (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) RankCircuits.Cash.Proof.Kind.ge q133
                             have q135 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨40, 0, 0⟩) rfl
                             have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q70) rfl
                             have q137 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             have q138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨40, 0, 0⟩) (⟨0, 240, 0⟩) q137 rfl
                             have q139 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) q139 (@Eq.refl Bool true)
                             have q141 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q142 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q138 q140 q141
                             have q143 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ q70) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre
                               (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre
                               (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                             have q144 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q136 q142 q143
                             have q145 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q134 q135 q144
                             have q146 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q62 q66) q145 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q147 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 20 RankCircuits.Cash.Proof.eps))
                             have q148 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                             let q149 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 20 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                             have q150 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q149 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q151 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q149 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q152 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q149
                             have q153 := @RankCircuits.Cash.Proof.left1 ℝ _ q8 q152 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q149) RankCircuits.Cash.Proof.z q8 q151 (@RankCircuits.Cash.Proof.azr ℝ q5 q8)
                             have q154 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q147 q148 q27 q150 q153
                             have q155 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q154)
                             have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q7) (@Eq.refl Bool true)
                             have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q149) (@Eq.refl Bool true)
                             let q158 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                             have q159 := @RankCircuits.Cash.Proof.aj ℝ q5 q158 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q149)
                             have q160 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q156 q157 q159
                             have q161 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q146 (RankCircuits.Cash.Proof.heqMul _ _ _ q155 q160) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q158 _ _ _ _
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ q158) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q162 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q58 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q163 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q58 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q164 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q149)
                             have q165 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q163 q164
                             have q166 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q54 q147 q25 q162 q165
                             have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q168 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q58) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q149) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q58)
                               (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q149) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q163 q167 q35
                             have q169 := RankCircuits.Cash.L.negD _ _ 4 q168 (RankCircuits.Cash.L.packD _ _ q166)
                             have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q58) rfl
                             have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q149) rfl
                             let q172 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q149
                             have q173 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@RankCircuits.Cash.Proof.aj ℝ q5 q59 q172)
                             have q174 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q16 q173 q169
                             have q175 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q59 q172) RankCircuits.Cash.Proof.Kind.eq q174
                             have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q58) rfl
                             have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q149) rfl
                             let q178 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q58
                             have q179 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q176 q177 (@RankCircuits.Cash.Proof.aj ℝ q5 q178 q152)
                             let q180 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)
                             have q181 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q180
                             let q182 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 4 RankCircuits.Cash.Proof.eps)
                             have q183 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q182
                             let q184 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q180) 1 RankCircuits.Cash.Proof.eps
                             have q185 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q184 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q186 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q184 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             let q187 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q182) 1 RankCircuits.Cash.Proof.eps
                             let q188 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q187
                             have q189 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q186 (@RankCircuits.Cash.Proof.azr ℝ q5 q188)
                             have q190 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q181 q183 q19 q185 q189
                             have q191 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q190)
                             have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q187) (@Eq.refl Bool true)
                             have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q184) (@Eq.refl Bool true)
                             let q194 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q184
                             have q195 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q187) q194
                             have q196 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q192 q193 q195
                             let q198 := RankCircuits.Cash.Proof.node q71 (RankCircuits.Cash.Proof.node q188 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55))
                             have q199 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q187 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q201 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q55)
                             have q202 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q200 q201
                             have q203 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q199 q202 q201
                             have q204 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q183 q72 q53 q21 (@RankCircuits.Cash.Proof.ajs ℝ q5 q188 q71) q203
                             have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q12) rfl
                             have q210 := fun (q207 : RankCircuits.Cash.L.D q180 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q208 1 1 _ (RankCircuits.Cash.L.packD _ _ q101) (RankCircuits.Cash.L.packD _ _ q101) q207 rfl
                             have q212 := fun (q206 : RankCircuits.Cash.L.D q182 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ (RankCircuits.Cash.L.refute _ _ q210) (RankCircuits.Cash.L.refute _ _ q210) q206 rfl
                             have q214 := fun (q205 : RankCircuits.Cash.L.D q52 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ 1 _ (RankCircuits.Cash.L.refute _ _ q212) (RankCircuits.Cash.L.packD _ _ q101) q205 rfl
                             have q215 := @RankCircuits.Cash.L.weaken ℝ _ q52 1 3 rfl (RankCircuits.Cash.L.refute _ _ q214)
                             have q216 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q187 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q217 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q218 := @RankCircuits.Cash.Proof.both ℝ _ q188 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q55) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q187) (RankCircuits.Cash.Proof.leaf
                               ⟨1, 0, 0⟩ q55) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q216 q217 q35
                             have q219 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q131 q218 q35
                             have q221 := fun (q197 : RankCircuits.Cash.L.D q198 3) => RankCircuits.Cash.L.orClash _ _ _ _ q204 q215 (RankCircuits.Cash.L.negD _ _ _ q219 q197)
                             have q222 := @RankCircuits.Cash.L.unpackD ℝ q5 q198 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q221)
                             have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q70) rfl
                             have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q187) rfl
                             have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q55) rfl
                             let q226 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q187
                             let q227 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q55
                             have q228 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q224 q225 (@RankCircuits.Cash.Proof.aj ℝ q5 q226 q227)
                             let q229 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q70
                             have q230 := @RankCircuits.Cash.Proof.aj ℝ q5 q229 (RankCircuits.Cash.Proof.node q226 q227)
                             have q231 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q223 q228 q230
                             have q232 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q187 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                             have q233 := @RankCircuits.Cash.Proof.right0 ℝ _ q226 q227 (RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q187) RankCircuits.Cash.Proof.z q227 q232 (@RankCircuits.Cash.Proof.azl ℝ q5 q227)
                             have q234 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q233 (@RankCircuits.Cash.Proof.aj ℝ q5 q227 q194)
                             have q235 := @RankCircuits.Cash.Proof.aj ℝ q5 q229 (RankCircuits.Cash.Proof.node q227 q194)
                             have q236 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q234 q235
                             have q237 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q191 q196) (RankCircuits.Cash.Proof.heqMul _ _ _ q222 q231) q236
                             have q238 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q175 q179) q237 (@RankCircuits.Cash.Proof.both ℝ _ q178 q152 q229 _ _ _ _
                               (@RankCircuits.Cash.Proof.aj ℝ _ q178 q229) (@RankCircuits.Cash.Proof.right0 ℝ _ q227 q194 q152 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q152 q227) (@RankCircuits.Cash.Proof.aj ℝ _ _ q194))
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q239 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q70 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q240 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q70 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                             have q241 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q184)
                             have q242 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q240 q241
                             have q243 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q72 q181 q208 q239 q242
                             have q244 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q184 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q245 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q70) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q184) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q70)
                               (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q184) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q240 q244 q35
                             have q246 := RankCircuits.Cash.L.negD _ _ 4 q245 (RankCircuits.Cash.L.packD _ _ q243)
                             have q247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q70) rfl
                             have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q184) rfl
                             let q249 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q184
                             have q250 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q247 q248 (@RankCircuits.Cash.Proof.aj ℝ q5 q71 q249)
                             have q251 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q16 q250 q246
                             have q252 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q71 q249) RankCircuits.Cash.Proof.Kind.eq q251
                             have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q70) rfl
                             have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q184) rfl
                             have q255 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q70) (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q184)
                             have q256 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q253 q254 q255
                             have q257 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                             have q258 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q259 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                             have q260 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q258 q259
                             have q261 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q10 q260)
                             have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q12 rfl
                             have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q137 rfl
                             have q264 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q262 q263 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q265 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q257 q264 q261
                             have q266 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                               (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q265
                             have q267 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨34243272847595854562817, 0, 892849999999⟩) rfl
                             have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨34243272847595854562817, 0, 892849999999⟩) (⟨34243272847595854562817, 0, 892849999999⟩) q12 rfl
                             have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨34243272847595854562817, 0, 892849999999⟩) (⟨0, 988051984964286, 17856⟩) q137 rfl
                             have q270 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q268 q269 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q271 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q266 q267 q270
                             have q272 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                             have q273 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                             have q274 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q275 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q273 q274
                             have q276 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q10 q275)
                             have q277 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q278 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q273 q277 q35
                             have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q12 rfl
                             have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q137 rfl
                             have q281 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q279 q280 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q282 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q272 q281 (RankCircuits.Cash.L.negD _ _ 1 q278 q276)
                             have q283 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                             have q284 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q42 q283 q35
                             have q285 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                               (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                               (RankCircuits.Cash.L.negD _ _ _ q284 q282)
                             have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨34243272847595854562817, 0, 892849999999⟩) (⟨0, 34243272847595854562817, 892849999999⟩) q12 rfl
                             have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨34243272847595854562817, 0, 892849999999⟩) (⟨988051999218863, 0, 17856⟩) q137 rfl
                             have q288 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q286 q287 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                             have q289 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q285 q267 q288
                             have q290 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 248775⟩) rfl
                             have q291 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             have q292 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q291 rfl
                             have q293 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q293 (@Eq.refl Bool true)
                             have q295 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                             have q296 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q297 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q295 q296
                             have q298 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q10 q85 q11 q87 q292 q294 q297 (@Eq.refl Bool true)
                             have q299 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨17857, 0, 0⟩) (⟨0, 17857, 0⟩) rfl
                             have q300 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q295 q299 q35
                             have q301 := RankCircuits.Cash.L.negD _ _ 1 q300 (RankCircuits.Cash.L.packD _ _ q298)
                             have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q137 rfl
                             have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q139 rfl
                             have q304 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q305 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q302 q303 q304
                             have q306 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q290 q305 q301
                             have q307 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 17857, 248775⟩) (⟨17857, 0, 248775⟩) rfl
                             have q308 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q277 q307 q35
                             have q309 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q308 q306)
                             have q310 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨9951040, 0, 17856⟩) rfl
                             have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9951040, 0, 17856⟩) (⟨0, 9951040, 17856⟩) q137 rfl
                             have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨9951040, 0, 17856⟩) (⟨40, 0, 0⟩) q139 rfl
                             have q313 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 9951040, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q314 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q311 q312 q313
                             have q315 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q309 q310 q314
                             have q316 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨988051999218863, 0, 17856⟩) (⟨0, 9951040, 17856⟩) (⟨988051989267823, 0, 17856⟩) rfl
                             have q317 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨988051989267823, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q318 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q316 q317
                             have q319 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 34243272847595854562817, 892849999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                               ⟨988051989267823, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                               (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                             have q320 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q318 q319
                             have q321 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q289 q315 q320
                             have q322 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨34243272847595854562817, 0, 892849999999⟩) (⟨0, 34243272847595854562817, 892849999999⟩) rfl
                             have q323 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 988051984964286, 17856⟩) (⟨988051989267823, 0, 17856⟩) (⟨241, 0, 0⟩) rfl
                             have q324 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨241, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q325 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q323 q324
                             have q326 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨241, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                             have q327 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q322 q325 q326
                             have q328 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q271 q321 q327
                             have q329 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q252 q256) q328 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                               (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                             have q330 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q70 (⟨8, 0, 0⟩) (⟨32, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                             let q331 := RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ q70
                             have q332 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q330 (@RankCircuits.Cash.Proof.aj ℝ q5 q178 q331)
                             have q333 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q184 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                             have q334 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q184) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨241, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                               (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                               (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q194 RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.node
                               (RankCircuits.Cash.Proof.leaf ⟨241, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                               (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q333 q326
                             let q335 := RankCircuits.Cash.Proof.node q152 q227
                             have q336 := @RankCircuits.Cash.Proof.aj ℝ q5 q335 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨241, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                             have q337 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q334 q336
                             have q338 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q178 q331) (RankCircuits.Cash.Proof.node q335 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨241, 0, 0⟩
                               (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩
                               (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))))
                             have q339 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q332 q337 q338
                             have q340 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q238 q329 q339
                             have q341 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q58 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                             have q342 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q70 (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                             have q343 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q58) (RankCircuits.Cash.Proof.leaf
                               ⟨0, 40, 0⟩ q70) q178 q331 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q341 q342 q35
                             have q344 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q343 (@RankCircuits.Cash.Proof.azl ℝ q5 q158)
                             have q345 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q149 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                             have q346 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q55 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                             have q347 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q149) (RankCircuits.Cash.Proof.leaf
                               ⟨8, 0, 0⟩ q55) q152 q227 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q345 q346 q35
                             have q348 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 240, 0⟩) (⟨241, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q349 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                             have q350 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q351 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q348 q349 q350
                             have q352 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q347 q351 q274
                             have q353 := @RankCircuits.Cash.Proof.aj ℝ q5 q158 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                             have q354 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q344 q352 q353
                             have q355 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q161 q340 q354
                             have q357 := fun (q1 : (¬-2 ≤ -q3 ^ 40 :)) => have q33 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q32 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                               have q37 := (RankCircuits.Cash.L.negD _ _ 1 q36 (RankCircuits.Cash.L.packD _ _ q33) :); have q41 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q16 q40 q37 :);
                               have q48 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q11 q47 (RankCircuits.Cash.L.negD _ _ _ q44 q41) :); have q50 := (fun (q4 : RankCircuits.Cash.L.D q9 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _
                               (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q10 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                               (@RankCircuits.Cash.Proof.left1 ℝ _ q8 _ _ _ q8 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q8)) _ _ _ _ (@RankCircuits.Cash.L.topD ℝ _ _) q15 q48 q4 rfl :);
                               have q51 := (@RankCircuits.Cash.L.unpackD ℝ q5 q9 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q50) :);
                               have q356 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q51 q355 (@RankCircuits.Cash.Proof.both ℝ _ q8 _ q158 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _
                               (@Eq.refl Bool true)) q258 q35) :); (RankCircuits.Cash.Proof.hfalse q356 :)
                             exact Classical.byContradiction q357)) n)
  have : (n:ℝ) ≤ e.s⁻¹ := le_trans (by exact_mod_cast hn) (dim_le e)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := e.s
   let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q5 : ℝ := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps)
   let q6 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q5) 1 RankCircuits.Cash.Proof.eps
   let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   let q8 := q2⁻¹
   let q9 := RankCircuits.Cash.Proof.pre (Real.log q8) 1 RankCircuits.Cash.Proof.eps
   let q10 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   have q11 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q5
   let q14 := RankCircuits.Cash.Proof.pre q2 40 RankCircuits.Cash.Proof.eps
   let q15 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   have q16 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 20 20 q16) rfl
   let q19 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps)
   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q16) rfl
   let q22 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 10 RankCircuits.Cash.Proof.eps)
   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q16) rfl
   let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps)
   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q16) rfl
   let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 4 RankCircuits.Cash.Proof.eps)
   have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q16) rfl
   let q31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
   have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q16) rfl
   have q33 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
   have q35 := fun (q30 : RankCircuits.Cash.L.D q31 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q32 1 1 _ (RankCircuits.Cash.L.packD _ _ q33) (RankCircuits.Cash.L.packD _ _ q33) q30 rfl
   have q37 := fun (q27 : RankCircuits.Cash.L.D q28 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ (RankCircuits.Cash.L.refute _ _ q35) (RankCircuits.Cash.L.refute _ _ q35) q27 rfl
   have q39 := fun (q24 : RankCircuits.Cash.L.D q25 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ 1 _ (RankCircuits.Cash.L.refute _ _ q37) (RankCircuits.Cash.L.packD _ _ q33) q24 rfl
   have q41 := fun (q21 : RankCircuits.Cash.L.D q22 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ _ _ (RankCircuits.Cash.L.refute _ _ q39) (RankCircuits.Cash.L.refute _ _ q39) q21 rfl
   have q43 := fun (q18 : RankCircuits.Cash.L.D q19 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q41) (RankCircuits.Cash.L.refute _ _ q41) q18 rfl
   have q45 := fun (q13 : RankCircuits.Cash.L.D q15 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ (RankCircuits.Cash.L.refute _ _ q43) (RankCircuits.Cash.L.refute _ _ q43) q13 rfl
   let q47 := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 q14
   let q49 := RankCircuits.Cash.Proof.pre q2 30 RankCircuits.Cash.Proof.eps
   let q50 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q49
   have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 15 15 q16) rfl
   let q53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 15 RankCircuits.Cash.Proof.eps)
   have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 14 1 q16) rfl
   let q56 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 14 RankCircuits.Cash.Proof.eps)
   have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 7 7 q16) rfl
   let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 7 RankCircuits.Cash.Proof.eps)
   have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 6 1 q16) rfl
   let q62 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 6 RankCircuits.Cash.Proof.eps)
   have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 3 3 q16) rfl
   let q65 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 3 RankCircuits.Cash.Proof.eps)
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 1 q16) rfl
   have q68 := fun (q64 : RankCircuits.Cash.L.D q65 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q66 _ 1 _ (RankCircuits.Cash.L.refute _ _ q35) (RankCircuits.Cash.L.packD _ _ q33) q64 rfl
   have q70 := fun (q61 : RankCircuits.Cash.L.D q62 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q63 _ _ _ (RankCircuits.Cash.L.refute _ _ q68) (RankCircuits.Cash.L.refute _ _ q68) q61 rfl
   have q72 := fun (q58 : RankCircuits.Cash.L.D q59 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q60 _ 1 _ (RankCircuits.Cash.L.refute _ _ q70) (RankCircuits.Cash.L.packD _ _ q33) q58 rfl
   have q74 := fun (q55 : RankCircuits.Cash.L.D q56 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q57 _ _ _ (RankCircuits.Cash.L.refute _ _ q72) (RankCircuits.Cash.L.refute _ _ q72) q55 rfl
   have q76 := fun (q52 : RankCircuits.Cash.L.D q53 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q54 _ 1 _ (RankCircuits.Cash.L.refute _ _ q74) (RankCircuits.Cash.L.packD _ _ q33) q52 rfl
   have q78 := fun (q48 : RankCircuits.Cash.L.D q50 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q51 _ _ _ (RankCircuits.Cash.L.refute _ _ q76) (RankCircuits.Cash.L.refute _ _ q76) q48 rfl
   have q79 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 1 _ q31 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q32)
     (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q66
   have q80 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q79 q63
   have q81 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q80 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q60
   have q82 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q81 q57
   have q83 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q82 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q54
   have q84 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q83 q51
   have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q86 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q84 q85) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q87 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast n)
   have q88 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q2 1 _ q31 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2)) q32) q29
   have q89 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q88 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q26
   have q90 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q89 q23
   have q91 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q90 q20
   have q92 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q91 q17
   have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q94 := RankCircuits.Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q14)
   have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q94 rfl
   have q96 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q87 (RankCircuits.Cash.Proof.normNeg _ _ _ q92 q93) q95
   have q97 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q96 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q98 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q99 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q100 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
   have q101 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q98 q99 q100
   have q102 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q86 (RankCircuits.Cash.Proof.normNeg _ _ _ q97 q101) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q98
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q104 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q106 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q104 q105 q100
   have q108 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q50
   have q109 := RankCircuits.Cash.L.linkNeg _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q99
   let q110 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47
   have q111 := @RankCircuits.Cash.Proof.left1 ℝ _ q50 q110 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47) RankCircuits.Cash.Proof.z q50 q99 (@RankCircuits.Cash.Proof.azr ℝ q4 q50)
   let q112 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q110) 1 RankCircuits.Cash.Proof.eps
   have q113 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q114 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q50) 1 RankCircuits.Cash.Proof.eps
   let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114
   have q116 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q113 (@RankCircuits.Cash.Proof.azl ℝ q4 q115)
   have q117 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q118 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q119 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q112
   let q120 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q112
   have q121 := @RankCircuits.Cash.Proof.both ℝ _ q119 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q114) q120 q115 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q117 q118 q100
   let q122 := RankCircuits.Cash.Proof.node q119 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q114)
   have q123 := RankCircuits.Cash.L.negD _ _ _ q121 (@RankCircuits.Cash.L.topD ℝ q4 q122)
   have q128 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q129 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q8) (RankCircuits.Cash.Proof.normNeg _ _ _ q87 q128) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q130 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q129 this
   have q131 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q132 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q133 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q131 q132 q100
   have q134 := RankCircuits.Cash.L.negD _ _ 5 q133 (RankCircuits.Cash.L.packD _ _ q130)
   have q137 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q138 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q139 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q137 q138 q100
   let q141 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6
   let q142 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q145 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q15) 1 RankCircuits.Cash.Proof.eps
   let q146 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q145
   let q147 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q119 q146) q141
   have q148 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q110
   have q149 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q15
   let q150 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q145
   have q151 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q145 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q152 := @RankCircuits.Cash.Proof.left1 ℝ _ q119 q146 q150 RankCircuits.Cash.Proof.z q119 q151 (@RankCircuits.Cash.Proof.azr ℝ q4 q119)
   have q153 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q154 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q119 q146) q141 q150 q7 q119 RankCircuits.Cash.Proof.z q119 q152 q153 (@RankCircuits.Cash.Proof.azr ℝ q4 q119)
   have q155 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q11 (RankCircuits.Cash.L.linkNeg _ _ _ q149 q93) q148 q95 (@RankCircuits.Cash.Proof.ajs ℝ q4 q7 q150) q154
   have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q6) rfl
   have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q112) (@Eq.refl Bool true)
   have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q145) (@Eq.refl Bool true)
   have q162 := @RankCircuits.Cash.Proof.mulL ℝ _ q119 q146 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q120 q150 (RankCircuits.Cash.Proof.node q120 q150) q160 q161 (@RankCircuits.Cash.Proof.aj ℝ q4 q120 q150)
   have q163 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q120 q150) q7
   have q164 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q162 q159 q163
   have q165 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q53
   let q166 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q53) 1 RankCircuits.Cash.Proof.eps
   have q167 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q166 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q168 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q166 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q169 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q166
   have q170 := @RankCircuits.Cash.Proof.left1 ℝ _ q115 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q166) q169 RankCircuits.Cash.Proof.z q115 q168 (@RankCircuits.Cash.Proof.azr ℝ q4 q115)
   have q171 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q165 q108 q51 q167 q170
   have q172 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q171)
   let q174 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q166
   let q175 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q56) 1 RankCircuits.Cash.Proof.eps
   let q176 := RankCircuits.Cash.Proof.pre (Real.log q2) 1 RankCircuits.Cash.Proof.eps
   let q177 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q176
   let q178 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q174 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q175)) q177
   have q179 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q56
   have q180 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q2)
   have q181 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q180
   let q182 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q175
   let q183 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q176
   have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q176 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q185 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q175 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q186 := @RankCircuits.Cash.Proof.left1 ℝ _ q174 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q175) q182 RankCircuits.Cash.Proof.z q174 q185 (@RankCircuits.Cash.Proof.azr ℝ q4 q174)
   have q187 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q186 q184 (@RankCircuits.Cash.Proof.azr ℝ q4 q174)
   have q188 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q179 q181 q165 q54 (@RankCircuits.Cash.Proof.aj ℝ q4 q182 q183) q187
   have q189 := @RankCircuits.Cash.L.weaken ℝ _ q53 1 3 rfl (RankCircuits.Cash.L.refute _ _ q76)
   have q191 := fun (q173 : RankCircuits.Cash.L.D q178 3) => RankCircuits.Cash.L.orClash _ _ _ _ q188 q189 q173
   have q192 := @RankCircuits.Cash.L.unpackD ℝ q4 q178 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q191)
   have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q176) rfl
   have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q166) (@Eq.refl Bool true)
   have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q175) (@Eq.refl Bool true)
   let q196 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q175
   have q197 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q194 q195 (@RankCircuits.Cash.Proof.aj ℝ q4 q169 q196)
   have q198 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q169 q196) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q176)
   have q199 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q197 q193 q198
   have q200 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q172 (RankCircuits.Cash.Proof.heqMul _ _ _ q192 q199) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q169 q196 _ q115 _ q170
     (@RankCircuits.Cash.Proof.aj ℝ _ q115 q196)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q202 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q31
   have q203 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q28
   let q204 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q31) 1 RankCircuits.Cash.Proof.eps
   have q205 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q204 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q206 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q204 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q207 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q28) 1 RankCircuits.Cash.Proof.eps
   let q208 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q207
   have q209 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q206 (@RankCircuits.Cash.Proof.azr ℝ q4 q208)
   have q210 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q202 q203 q29 q205 q209
   have q211 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q210)
   have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q207) (@Eq.refl Bool true)
   have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q204) (@Eq.refl Bool true)
   let q214 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q207
   have q215 := @RankCircuits.Cash.Proof.aj ℝ q4 q214 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q204)
   have q216 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q212 q213 q215
   have q217 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
   have q218 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q219 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q220 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q221 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q219 q220
   have q222 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q218 q221)
   have q223 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q224 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q219 q223 q100
   have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q16 rfl
   have q226 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q226 rfl
   have q228 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q225 q227 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q229 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q217 q228 (RankCircuits.Cash.L.negD _ _ 1 q224 q222)
   have q230 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
     (⟨50000000, 0, 34657358⟩) rfl
   have q231 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q98 q230 q100
   have q232 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q231 q229)
   have q233 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨3847542254966092374351, 0, 446424999999⟩) rfl
   have q234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3847542254966092374351, 0, 446424999999⟩) (⟨0, 3847542254966092374351, 446424999999⟩) q16 rfl
   have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨3847542254966092374351, 0, 446424999999⟩) (⟨222033205413378, 0, 17856⟩) q226 rfl
   have q236 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q234 q235 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q237 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q232 q233 q236
   have q238 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q211 q216) q237 (@RankCircuits.Cash.Proof.left0 ℝ _ q214 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q214 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q214 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q240 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q65) 1 RankCircuits.Cash.Proof.eps
   let q241 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q240
   let q242 := RankCircuits.Cash.Proof.node q241 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q204) q177)
   have q243 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q65
   let q244 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q204
   have q245 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q204 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q246 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q204) q177 q244 q183 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q245 q184 q100
   have q247 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q246 (@RankCircuits.Cash.Proof.azr ℝ q4 q241)
   have q248 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q202 q181 q243 q66 (@RankCircuits.Cash.Proof.aj ℝ q4 q244 q183) q247
   have q249 := @RankCircuits.Cash.L.weaken ℝ _ q65 1 3 rfl (RankCircuits.Cash.L.refute _ _ q68)
   have q251 := fun (q239 : RankCircuits.Cash.L.D q242 3) => RankCircuits.Cash.L.orClash _ _ _ _ q248 q249 q239
   have q252 := @RankCircuits.Cash.L.unpackD ℝ q4 q242 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q251)
   have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q240) (@Eq.refl Bool true)
   have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q204) rfl
   have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q176) rfl
   let q256 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q204
   let q257 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q176
   have q258 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q254 q255 (@RankCircuits.Cash.Proof.aj ℝ q4 q256 q257)
   let q259 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q240
   have q260 := @RankCircuits.Cash.Proof.aj ℝ q4 q259 (RankCircuits.Cash.Proof.node q256 q257)
   have q261 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q253 q258 q260
   have q262 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
   have q263 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q264 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
   have q265 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q263 q264
   have q266 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q218 q265)
   have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q16 rfl
   have q268 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q226 rfl
   have q269 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q267 q268 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q270 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q262 q269 q266
   have q271 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q270
   have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3847542254966092374351, 0, 446424999999⟩) (⟨3847542254966092374351, 0, 446424999999⟩) q16 rfl
   have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨3847542254966092374351, 0, 446424999999⟩) (⟨0, 222033202210116, 17856⟩) q226 rfl
   have q274 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q272 q273 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q275 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q271 q233 q274
   have q276 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q252 q261) q275 (@RankCircuits.Cash.Proof.left0 ℝ _ q259 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q259 _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q259 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q277 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q59
   let q278 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q59) 1 RankCircuits.Cash.Proof.eps
   have q279 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q278 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q280 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q278 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q281 := @RankCircuits.Cash.Proof.left1 ℝ _ q182 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q278) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q278) RankCircuits.Cash.Proof.z q182 q280 (@RankCircuits.Cash.Proof.azr ℝ q4 q182)
   have q282 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q277 q179 q57 q279 q281
   have q283 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q282)
   have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q175) rfl
   have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q278) (@Eq.refl Bool true)
   let q286 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q175
   let q287 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q278
   have q288 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q284 q285 (@RankCircuits.Cash.Proof.aj ℝ q4 q286 q287)
   have q289 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q19
   let q290 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q19) 1 RankCircuits.Cash.Proof.eps
   have q291 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q290 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q292 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q290 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q293 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q290
   let q294 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q290
   have q295 := @RankCircuits.Cash.Proof.left1 ℝ _ q150 q293 q294 RankCircuits.Cash.Proof.z q150 q292 (@RankCircuits.Cash.Proof.azr ℝ q4 q150)
   have q296 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q289 q149 q17 q291 q295
   have q297 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q296)
   have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q145) rfl
   have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q290) (@Eq.refl Bool true)
   have q300 := @RankCircuits.Cash.Proof.mulL ℝ _ q150 q293 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q146 q294 (RankCircuits.Cash.Proof.node q146 q294) q298 q299 (@RankCircuits.Cash.Proof.aj ℝ q4 q146 q294)
   have q301 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q283 q288) (RankCircuits.Cash.Proof.heqMul _ _ _ q297 q300) (@RankCircuits.Cash.Proof.both ℝ _ q286 q287 q146 q294 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q286 q146) (@RankCircuits.Cash.Proof.aj ℝ _ q287 q294) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q302 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q25
   have q303 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q22
   let q304 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q25) 1 RankCircuits.Cash.Proof.eps
   have q305 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q304 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q306 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q304 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q307 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q22) 1 RankCircuits.Cash.Proof.eps
   let q308 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q307
   have q309 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q306 (@RankCircuits.Cash.Proof.azr ℝ q4 q308)
   have q310 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q302 q303 q23 q305 q309
   have q311 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q310)
   have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q307) (@Eq.refl Bool true)
   have q313 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q304) (@Eq.refl Bool true)
   let q314 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q307
   let q315 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q304
   have q316 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q312 q313 (@RankCircuits.Cash.Proof.aj ℝ q4 q314 q315)
   have q317 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q301 (RankCircuits.Cash.Proof.heqMul _ _ _ q311 q316) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q314 q315 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q314)
     (@RankCircuits.Cash.Proof.ajs ℝ _ _ q315) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q318 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q286 q146) q314
   let q319 := RankCircuits.Cash.Proof.node q259 q318
   have q320 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 222033202210116, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q319
   have q321 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q259 q318) q320
   let q322 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 222033202210116, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q319
   have q323 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨3847542254966092374351, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) q322
   have q324 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q321 q323
   let q325 := RankCircuits.Cash.Proof.node q257 q294
   have q326 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q257 q294) (@RankCircuits.Cash.Proof.aj ℝ q4 q287 q325)
   let q327 := RankCircuits.Cash.Proof.node q315 q256
   let q328 := RankCircuits.Cash.Proof.node q287 q325
   have q329 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q256 q315) q326 (@RankCircuits.Cash.Proof.aj ℝ q4 q327 q328)
   have q330 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨3847542254966092374351, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) q322) (RankCircuits.Cash.Proof.node q327 q328)
   have q331 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q324 q329 q330
   have q332 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q276 q317 q331
   have q333 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 3847542254966092374351, 446424999999⟩) (⟨3847542254966092374351, 0, 446424999999⟩) rfl
   have q334 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨222033205413378, 0, 17856⟩)
     (⟨0, 222033202210116, 17856⟩) (⟨3203262, 0, 17856⟩) rfl
   have q335 := @RankCircuits.Cash.Proof.aj ℝ q4 q214 (RankCircuits.Cash.Proof.leaf ⟨3203262, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q336 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q334 q335
   let q337 := RankCircuits.Cash.Proof.node q214 (RankCircuits.Cash.Proof.leaf ⟨3203262, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q338 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q336 (@RankCircuits.Cash.Proof.aj ℝ q4 q337 q319)
   let q339 := RankCircuits.Cash.Proof.node q337 q319
   have q340 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q333 q338 (@RankCircuits.Cash.Proof.azl ℝ q4 q339)
   have q341 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q204 (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   let q342 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q204
   have q343 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q341 (@RankCircuits.Cash.Proof.aj ℝ q4 q315 q342)
   let q344 := RankCircuits.Cash.Proof.node q315 q342
   have q345 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q343 (@RankCircuits.Cash.Proof.aj ℝ q4 q344 q328)
   have q346 := @RankCircuits.Cash.Proof.aj ℝ q4 q339 (RankCircuits.Cash.Proof.node q344 q328)
   have q347 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q340 q345 q346
   have q348 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q238 q332 q347
   have q349 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q175 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q350 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q351 := @RankCircuits.Cash.Proof.both ℝ _ q196 q150 q286 q146 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q349 q350 q100
   have q352 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q286 q146) q314 (RankCircuits.Cash.Proof.node q196 q150) RankCircuits.Cash.Proof.z q314 q351 (@RankCircuits.Cash.Proof.azl ℝ q4 q314)
   have q353 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q352 (@RankCircuits.Cash.Proof.aj ℝ q4 q259 q314)
   let q354 := RankCircuits.Cash.Proof.node q259 q314
   have q355 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q353 (@RankCircuits.Cash.Proof.aj ℝ q4 q337 q354)
   have q356 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q120 q115) (RankCircuits.Cash.Proof.node q337 q354)
   have q357 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q355 q356
   let q358 := RankCircuits.Cash.Proof.node q7 q342
   have q359 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q7 q342) (@RankCircuits.Cash.Proof.aj ℝ q4 q315 q358)
   have q360 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q176 (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨0, 10, 0⟩) rfl
   let q361 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q176
   have q362 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q360 (@RankCircuits.Cash.Proof.aj ℝ q4 q361 q294)
   let q363 := RankCircuits.Cash.Proof.node q361 q294
   have q364 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q362 (@RankCircuits.Cash.Proof.aj ℝ q4 q287 q363)
   have q365 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q315 q358) (RankCircuits.Cash.Proof.node q287 q363)
   have q366 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q359 q364 q365
   have q367 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q357 q366 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q370 := RankCircuits.Cash.Proof.node q208 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q304) q183)
   have q371 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q207 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q372 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q304
   have q373 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q184 (@RankCircuits.Cash.Proof.azr ℝ q4 q372)
   have q374 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q371 q373 (@RankCircuits.Cash.Proof.azl ℝ q4 q372)
   have q375 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q203 q181 q302 q26 (@RankCircuits.Cash.Proof.aj ℝ q4 q208 q183) q374
   have q376 := @RankCircuits.Cash.L.weaken ℝ _ q25 1 3 rfl (RankCircuits.Cash.L.refute _ _ q39)
   have q377 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q207 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q378 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q304 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q379 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q176 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q380 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q304) q183 q372 q177 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q378 q379 q100
   have q381 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q377 q380 q100
   have q383 := fun (q369 : RankCircuits.Cash.L.D q370 3) => RankCircuits.Cash.L.orClash _ _ _ _ q375 q376 (RankCircuits.Cash.L.negD _ _ _ q381 q369)
   have q384 := @RankCircuits.Cash.L.unpackD ℝ q4 q370 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q383)
   have q385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q207) rfl
   have q386 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q304) rfl
   have q387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q176) rfl
   let q388 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q304
   let q389 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q176
   have q390 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q386 q387 (@RankCircuits.Cash.Proof.aj ℝ q4 q388 q389)
   let q391 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q207
   have q392 := @RankCircuits.Cash.Proof.aj ℝ q4 q391 (RankCircuits.Cash.Proof.node q388 q389)
   have q393 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q385 q390 q392
   have q398 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q176 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q399 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q176 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q400 := @RankCircuits.Cash.Proof.left1 ℝ _ q244 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q176) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q176) RankCircuits.Cash.Proof.z q244 q399 (@RankCircuits.Cash.Proof.azr ℝ q4 q244)
   have q401 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q181 q202 q32 q398 q400
   have q402 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q401)
   have q403 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q204) rfl
   have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q176) rfl
   have q405 := @RankCircuits.Cash.Proof.aj ℝ q4 q256 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q176)
   have q406 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q403 q404 q405
   have q408 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q176 (⟨8, 0, 0⟩) (⟨16, 0, 0⟩) (⟨24, 0, 0⟩) rfl
   let q409 := RankCircuits.Cash.Proof.node q388 q256
   let q410 := RankCircuits.Cash.Proof.leaf ⟨24, 0, 0⟩ q176
   have q411 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q388 q256) q408 (@RankCircuits.Cash.Proof.aj ℝ q4 q409 q410)
   have q412 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q122 q391) (RankCircuits.Cash.Proof.node q409 q410)
   have q413 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q391 q122) q411 q412
   have q415 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
   have q416 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q62
   have q417 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q240 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q418 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q240 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q419 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q62) 1 RankCircuits.Cash.Proof.eps
   let q420 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q419
   have q421 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q418 (@RankCircuits.Cash.Proof.azl ℝ q4 q420)
   have q422 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q243 q416 q63 q417 q421
   have q423 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q419 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q424 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q418 q423 q100
   have q425 := RankCircuits.Cash.L.negD _ _ 4 q424 (RankCircuits.Cash.L.packD _ _ q422)
   have q426 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q240) rfl
   have q427 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q419) rfl
   let q428 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q419
   have q429 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q426 q427 (@RankCircuits.Cash.Proof.aj ℝ q4 q241 q428)
   have q430 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q415 q429 q425
   have q431 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q241 q428) RankCircuits.Cash.Proof.Kind.eq q430
   have q432 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q240) rfl
   have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q419) rfl
   let q434 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q240
   have q435 := @RankCircuits.Cash.Proof.aj ℝ q4 q434 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q419)
   have q436 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q432 q433 q435
   let q438 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q420 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q278)) q183
   have q439 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q419 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q440 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q278
   have q441 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q439 (@RankCircuits.Cash.Proof.azl ℝ q4 q440)
   have q442 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q441 q184 (@RankCircuits.Cash.Proof.azr ℝ q4 q440)
   have q443 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q416 q181 q277 q60 (@RankCircuits.Cash.Proof.aj ℝ q4 q420 q183) q442
   have q444 := @RankCircuits.Cash.L.weaken ℝ _ q59 1 3 rfl (RankCircuits.Cash.L.refute _ _ q72)
   have q445 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q278 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q446 := @RankCircuits.Cash.Proof.both ℝ _ q420 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q278) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q419) q440 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q423 q445 q100
   have q447 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q446 q379 q100
   have q449 := fun (q437 : RankCircuits.Cash.L.D q438 3) => RankCircuits.Cash.L.orClash _ _ _ _ q443 q444 (RankCircuits.Cash.L.negD _ _ _ q447 q437)
   have q450 := @RankCircuits.Cash.L.unpackD ℝ q4 q438 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q449)
   have q451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q176) rfl
   have q452 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q419) rfl
   have q453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q278) rfl
   let q454 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q419
   let q455 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q278
   have q456 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q452 q453 (@RankCircuits.Cash.Proof.aj ℝ q4 q454 q455)
   let q457 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q176
   have q458 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q454 q455) q457
   have q459 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q456 q451 q458
   have q460 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q419 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q461 := @RankCircuits.Cash.Proof.right0 ℝ _ q454 q455 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q419) RankCircuits.Cash.Proof.z q455 q460 (@RankCircuits.Cash.Proof.azl ℝ q4 q455)
   have q462 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q461 (@RankCircuits.Cash.Proof.aj ℝ q4 q455 q457)
   have q463 := @RankCircuits.Cash.Proof.aj ℝ q4 q434 (RankCircuits.Cash.Proof.node q455 q457)
   have q464 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q462 q463
   have q465 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q431 q436) (RankCircuits.Cash.Proof.heqMul _ _ _ q450 q459) q464
   have q466 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 248775⟩) rfl
   have q467 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q468 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
   have q469 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15625, 0, 0⟩) rfl
   have q470 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q470 rfl
   have q472 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q472 (@Eq.refl Bool true)
   have q474 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩)
     (⟨248776, 0, 0⟩) rfl
   have q475 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q476 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q474 q475
   have q477 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q218 q467 q468 q469 q471 q473 q476 (@Eq.refl Bool true)
   have q478 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨17857, 0, 0⟩)
     (⟨0, 17857, 0⟩) rfl
   have q479 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q474 q478 q100
   have q480 := RankCircuits.Cash.L.negD _ _ 1 q479 (RankCircuits.Cash.L.packD _ _ q477)
   have q481 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q226 rfl
   have q482 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q483 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q482 (@Eq.refl Bool true)
   have q484 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q485 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q481 q483 q484
   have q486 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q466 q485 q480
   have q487 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 17857, 248775⟩)
     (⟨17857, 0, 248775⟩) rfl
   have q488 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q223 q487 q100
   have q489 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q488 q486)
   have q490 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2238984, 0, 17856⟩) rfl
   have q491 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2238984, 0, 17856⟩) (⟨0, 2238984, 17856⟩) q226 rfl
   have q492 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨2238984, 0, 17856⟩) (⟨9, 0, 0⟩) q482 rfl
   have q493 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2238984, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨9, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q494 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q491 q492 q493
   have q495 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q489 q490 q494
   have q496 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q465 q495 (@RankCircuits.Cash.Proof.both ℝ _ q434 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q434 _)
     (@RankCircuits.Cash.Proof.left0 ℝ _ q455 q457 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q455 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q457)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q497 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q138 q184 q100
   have q498 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q2))
   have q499 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q8)
   have q500 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q501 := @RankCircuits.Cash.Proof.normSub ℝ _ (-Real.log q2) (Real.log q8) q177 q10 (RankCircuits.Cash.Proof.node q10 q177) (RankCircuits.Cash.Proof.normNeg _ _ _ q180 q379) (RankCircuits.Cash.Proof.normNeg _ _ _ q499 q500)
     (@RankCircuits.Cash.Proof.ajs ℝ q4 q177 q10)
   have q502 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q501 q498
   have q503 := RankCircuits.Cash.L.negD _ _ 4 q497 (RankCircuits.Cash.L.packD _ _ q502)
   have q504 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q142 q183) RankCircuits.Cash.Proof.Kind.eq q503
   have q505 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q9) rfl
   have q506 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q176) rfl
   have q507 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q505 q506 (@RankCircuits.Cash.Proof.aj ℝ q4 q10 q177)
   have q509 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
   have q510 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
   have q511 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q16 rfl
   have q512 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
     (⟨6, 0, 0⟩) rfl
   have q513 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
   have q514 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q16 rfl
   have q515 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨3, 0, 0⟩) rfl
   have q516 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q16 rfl
   have q517 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨2, 0, 0⟩) rfl
   have q518 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q218 q218 q468 q468 q516 q517
   have q519 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q518 q218 q513 q468 q514 q515
   have q520 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q519 q519 q510 q510 q511 q512
   have q521 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨64, 0, 0⟩) rfl
   have q522 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q16 rfl
   have q523 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q520 q467 q521 q469 q522 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q524 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
   have q525 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
   have q526 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
   have q527 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have q528 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q529 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q527 q528 q100
   have q530 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q509 q523 q524 q525 q526 q529
   have q531 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q16 rfl
   have q532 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q533 := RankCircuits.Cash.L.posScaleD _ _ _ _ q524 q531 q532
   have q534 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
   have q535 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q16 rfl
   have q536 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000000) q535
   have q537 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q536 q531
   have q538 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 1000000) q537
   let q539 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   have q540 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q539 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q541 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q540
   have q542 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q539)
   have q543 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q538 q541 q542
   have q544 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q543 (And.right (ssmall e))
   have q545 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q539) rfl
   have q546 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q526 q545 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q547 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q525 q546 (RankCircuits.Cash.L.packD _ _ q544)
   have q548 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q539 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have q549 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q98 q548 q100
   have q550 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q16 rfl
   have q551 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q539) rfl
   have q552 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q550 q551 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q553 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q524 q552 (RankCircuits.Cash.L.negD _ _ _ q549 q547)
   have q554 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6, 0, 0⟩) rfl
   have q555 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q226 rfl
   have q556 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q176) rfl
   have q557 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) q482 rfl
   have q558 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q183
   have q559 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q557 q556 q558
   have q560 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q183)
   have q561 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q555 q559 q560
   have q563 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have q564 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q539)
   have q565 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q563 q564
   have q566 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
   have q567 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q568 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q567 (@RankCircuits.Cash.Proof.azl ℝ q4 q183)
   have q569 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q566 q568 (@RankCircuits.Cash.Proof.azl ℝ q4 q183)
   have q571 := fun (q508 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q176))) 1) => have q562 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q554 q561 q508 :);
     (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q181 q530 q565 q569 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q33) q533 q553 q562 (@Eq.refl Bool true) :)
   have q572 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q176 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
   have q573 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
   have q574 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q573 q572 q100
   have q575 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q223 q574 q100
   have q576 := RankCircuits.Cash.L.negD _ _ _ q575 (RankCircuits.Cash.L.refute _ _ q571)
   have q577 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q176))) RankCircuits.Cash.Proof.Kind.ge q576
   have q578 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨54, 0, 0⟩) rfl
   have q579 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨54, 0, 0⟩) (⟨0, 54, 0⟩) q226 rfl
   have q580 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨54, 0, 0⟩) (⟨0, 9, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q176) rfl
   have q581 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨54, 0, 0⟩) (⟨0, 9, 0⟩) q482 rfl
   let q582 := RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ q176
   have q583 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q582
   have q584 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q581 q580 q583
   have q585 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 54, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q582)
   have q586 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q579 q584 q585
   have q587 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q577 q578 q586
   have q588 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q176 (⟨0, 1, 0⟩) (⟨0, 9, 0⟩) (⟨0, 10, 0⟩) rfl
   let q589 := RankCircuits.Cash.Proof.node q10 q361
   have q590 := @RankCircuits.Cash.Proof.left1 ℝ _ q10 q177 q582 q361 q589 q588 (@RankCircuits.Cash.Proof.aj ℝ q4 q10 q361)
   have q591 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q589
   have q592 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q590 q591
   have q593 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 54, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 9, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q589)
   have q594 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q592 q593
   have q595 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q504 q507) q587 q594
   have q596 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q307 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q597 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q307 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q598 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q290)
   have q599 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q597 q598
   have q600 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q303 q289 q20 q596 q599
   have q601 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q290 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q602 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q307) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q290) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q307) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q290) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q597 q601 q100
   have q603 := RankCircuits.Cash.L.negD _ _ 4 q602 (RankCircuits.Cash.L.packD _ _ q600)
   have q604 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q307) rfl
   have q605 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q290) rfl
   let q606 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q290
   have q607 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q604 q605 (@RankCircuits.Cash.Proof.aj ℝ q4 q308 q606)
   have q608 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q415 q607 q603
   have q609 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q308 q606) RankCircuits.Cash.Proof.Kind.eq q608
   have q610 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q307) rfl
   have q611 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q290) rfl
   let q612 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q307
   have q613 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q610 q611 (@RankCircuits.Cash.Proof.aj ℝ q4 q612 q293)
   have q614 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q595 (RankCircuits.Cash.Proof.heqMul _ _ _ q609 q613) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q612 q293 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q612)
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ q589 q293 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q589 q293) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q615 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨9, 0, 0⟩) (⟨0, 9, 0⟩) rfl
   have q616 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q615 (@RankCircuits.Cash.Proof.azr ℝ q4 q455)
   have q617 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q176 (⟨0, 4, 0⟩) (⟨0, 10, 0⟩) (⟨0, 14, 0⟩) rfl
   let q618 := RankCircuits.Cash.Proof.leaf ⟨0, 14, 0⟩ q176
   have q619 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q617 (@RankCircuits.Cash.Proof.aj ℝ q4 q10 q618)
   let q620 := RankCircuits.Cash.Proof.node q10 q618
   have q621 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q619 (@RankCircuits.Cash.Proof.aj ℝ q4 q620 q293)
   let q622 := RankCircuits.Cash.Proof.node q620 q293
   have q623 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q616 q621 (@RankCircuits.Cash.Proof.aj ℝ q4 q455 q622)
   have q624 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2238984, 17856⟩) (⟨0, 54, 0⟩)
     (⟨0, 3203262, 17856⟩) rfl
   let q625 := RankCircuits.Cash.Proof.node q434 q612
   have q626 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 3203262, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q625
   have q627 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q624 (@RankCircuits.Cash.Proof.aj ℝ q4 q434 q612) q626
   have q628 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3203262, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q625) (RankCircuits.Cash.Proof.node q455 q622)
   have q629 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q627 q623 q628
   have q630 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q496 q614 q629
   have q631 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q176 (⟨24, 0, 0⟩) (⟨0, 14, 0⟩) (⟨10, 0, 0⟩) rfl
   let q632 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q176
   have q633 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q631 (@RankCircuits.Cash.Proof.aj ℝ q4 q10 q632)
   let q634 := RankCircuits.Cash.Proof.node q10 q632
   have q635 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q633 (@RankCircuits.Cash.Proof.aj ℝ q4 q634 q293)
   let q636 := RankCircuits.Cash.Proof.node q634 q293
   have q637 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q635 (@RankCircuits.Cash.Proof.aj ℝ q4 q455 q636)
   let q638 := RankCircuits.Cash.Proof.node q455 q636
   have q639 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q637 (@RankCircuits.Cash.Proof.aj ℝ q4 q409 q638)
   have q640 := @RankCircuits.Cash.Proof.aj ℝ q4 q391 (RankCircuits.Cash.Proof.leaf ⟨0, 3203262, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q641 := RankCircuits.Cash.Proof.node q391 (RankCircuits.Cash.Proof.leaf ⟨0, 3203262, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q642 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q640 (@RankCircuits.Cash.Proof.aj ℝ q4 q641 q625)
   let q643 := RankCircuits.Cash.Proof.node q641 q625
   have q644 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q642 (@RankCircuits.Cash.Proof.aj ℝ q4 q122 q643)
   have q645 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q122 q643) (RankCircuits.Cash.Proof.node q409 q638)
   have q646 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q644 q639 q645
   have q648 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q240 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q649 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q307 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q650 := @RankCircuits.Cash.Proof.both ℝ _ q259 q314 q434 q612 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q648 q649 q100
   have q651 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q207 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q652 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3203262, 0, 17856⟩)
     (⟨0, 3203262, 17856⟩) rfl
   have q653 := @RankCircuits.Cash.Proof.both ℝ _ q214 (RankCircuits.Cash.Proof.leaf ⟨3203262, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q391 (RankCircuits.Cash.Proof.leaf ⟨0, 3203262, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q651 q652 q100
   have q654 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q653 q650 q100
   have q655 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q656 := @RankCircuits.Cash.Proof.both ℝ _ q120 q115 q119 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q114) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q113 q655 q100
   have q657 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q656 q654 q100
   have q658 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q304 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q659 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q204 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q660 := @RankCircuits.Cash.Proof.left1 ℝ _ q7 q342 q256 RankCircuits.Cash.Proof.z q7 q659 (@RankCircuits.Cash.Proof.azr ℝ q4 q7)
   have q661 := @RankCircuits.Cash.Proof.both ℝ _ q315 q358 q388 q256 RankCircuits.Cash.Proof.z q7 q7 q658 q660 (@RankCircuits.Cash.Proof.azl ℝ q4 q7)
   have q662 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q278 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q663 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q176 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have q664 := @RankCircuits.Cash.Proof.right1 ℝ _ q10 q632 q361 RankCircuits.Cash.Proof.z q10 q663 (@RankCircuits.Cash.Proof.azr ℝ q4 q10)
   have q665 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q290 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q666 := @RankCircuits.Cash.Proof.both ℝ _ q361 q294 q634 q293 q10 RankCircuits.Cash.Proof.z q10 q664 q665 (@RankCircuits.Cash.Proof.azr ℝ q4 q10)
   have q667 := @RankCircuits.Cash.Proof.both ℝ _ q287 q363 q455 q636 RankCircuits.Cash.Proof.z q10 q10 q662 q666 (@RankCircuits.Cash.Proof.azl ℝ q4 q10)
   have q668 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q315 q358) (RankCircuits.Cash.Proof.node q287 q363) q409 q638 q7 q10 (RankCircuits.Cash.Proof.node q7 q10) q661 q667 (@RankCircuits.Cash.Proof.aj ℝ q4 q7 q10)
   have q669 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q657 q668 (@RankCircuits.Cash.Proof.azl ℝ _ _)
   have q671 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q153 q500 q100
   have q673 := fun (q1 : (¬1 - q2 ^ 30 ≤ 1 + Nat.cast n * -q2 ^ 40 :)) => have q103 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q102 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q107 := (RankCircuits.Cash.L.negD _ _ 1 q106 (RankCircuits.Cash.L.packD _ _ q103) :); have q125 := (fun (q46 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47) 6) =>
     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q108 q109 q111 q116 _ _ 2 7 (RankCircuits.Cash.L.refute _ _ q78) q46 q107 q123 (@Eq.refl Bool true) :); have q127 := (fun (q12 : RankCircuits.Cash.L.D q5 6) =>
     RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preL ℝ _ _ _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ q12 (RankCircuits.Cash.L.refute _ _ q45)
     (RankCircuits.Cash.L.refute _ _ q125) rfl :); have q136 := (fun (q3 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q7 q10) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q11 (@RankCircuits.Cash.L.linkGiven ℝ _ _ q8 _ _
     (@RankCircuits.Cash.Proof.normAtom ℝ _ q8) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q5 _ _ q5 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ q5))
     (@RankCircuits.Cash.Proof.left1 ℝ _ q7 q10 _ _ q7 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ q7)) _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q127) (@RankCircuits.Cash.L.topD ℝ _ _) q134 q3 rfl :);
     have q140 := (RankCircuits.Cash.L.negD _ _ _ q139 (RankCircuits.Cash.L.refute _ _ q136) :); have q143 := (@RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q141 q142) RankCircuits.Cash.Proof.Kind.ge q140 :);
     have q157 := (fun (q144 : RankCircuits.Cash.L.D q147 3) => RankCircuits.Cash.L.orClash _ _ _ _ q155 (@RankCircuits.Cash.L.negD ℝ _ _ q110 3 q105 (@RankCircuits.Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true)
     (RankCircuits.Cash.L.refute _ _ q125))) q144 :); have q158 := (@RankCircuits.Cash.L.unpackD ℝ q4 q147 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q157) :);
     have q201 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q158 q164) q200 (@RankCircuits.Cash.Proof.both ℝ _ _ q7 _ _ _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q120 q150 q115 q196 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q120 q115) (@RankCircuits.Cash.Proof.ajs ℝ _ q150 q196) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q7 _)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q368 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q201 q348 q367 :); have q396 := (fun (q394 : RankCircuits.Cash.L.D q122 6) =>
     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q108 q109 q111 q116 _ _ 2 5 (RankCircuits.Cash.L.refute _ _ q78) (@RankCircuits.Cash.L.topD ℝ _ _) q107 (@RankCircuits.Cash.L.negD ℝ _ q122 _ 6 q121 q394) rfl :);
     have q397 := (@RankCircuits.Cash.L.unpackD ℝ q4 q122 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q396) :); have q407 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q397 (RankCircuits.Cash.Proof.heqMul _ _ _ q402 q406)
     (@RankCircuits.Cash.Proof.aj ℝ _ q122 _) :); have q414 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q384 q393) q407 q413 :);
     have q647 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q414 q630 q646 :);
     have q670 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q368 q647 q669 :); have q672 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q143 q670 q671 :);
     (RankCircuits.Cash.Proof.hfalse q672 :)
   exact Classical.byContradiction q673)

namespace Target
variable {e} {Z : Sector (I e)} (T : Target e Z)

def n (i : I e) := ⌈2 * U e * (1+t e) / T.w i⌉₊
abbrev Key := ∀ i : I e, Fin (T.n i)
def side (i) := 2 * U e / T.n i
def center (k : T.Key) (i) := knot (2*U e) (k i)

theorem w_pos (i) : 0 < T.w i := e.eps_pos.trans_le (T.range i).1

theorem n_pos (i) : 0 < T.n i :=
  Nat.ceil_pos.mpr <| div_pos (mul_pos (double_pos e) (by linarith [t_pos e])) (T.w_pos i)

theorem side_pos (i) : 0 < T.side i :=
  div_pos (double_pos e) (by exact_mod_cast T.n_pos i)

theorem side_upper (i) : (1+t e) * T.side i ≤ T.w i := by
  have h : 2 * U e * (1+t e) / T.w i ≤ T.n i := Nat.le_ceil _
  rw [div_le_iff₀ (T.w_pos i)] at h
  rw [side, ← mul_div_assoc, div_le_iff₀ (by exact_mod_cast T.n_pos i)]
  simpa [mul_comm] using h

set_option maxHeartbeats 4000000 in
theorem side_small (i) : T.side i ≤ e.s^100 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := side T i
   let q3 := e.s
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q6 := RankCircuits.Cash.Proof.pre (T.w i) 1 RankCircuits.Cash.Proof.eps
   let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
   let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   have q10 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q7
   have q11 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
   have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q13 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.azl ℝ q5 q7)
   let q16 := q3⁻¹
   let q17 := RankCircuits.Cash.Proof.pre q16 100 RankCircuits.Cash.Proof.eps
   let q18 := RankCircuits.Cash.Proof.pre q2 1 q17
   let q19 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18
   let q20 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   let q21 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q20
   let q22 := RankCircuits.Cash.Proof.node q19 q21
   have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q20) rfl
   have q24 := RankCircuits.Cash.Proof.preR q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q17)
   have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
   let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q17
   have q27 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q26 q21 q21 q19 q22 q23 q25 (@RankCircuits.Cash.Proof.ajs ℝ q5 q21 q19)
   let q29 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q26
   have q30 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q26
   have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q32 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.azl ℝ q5 q26)
   have q34 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 50 50 q34) rfl
   let q37 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q16 50 RankCircuits.Cash.Proof.eps)
   have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 25 25 q34) rfl
   let q40 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q16 25 RankCircuits.Cash.Proof.eps)
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 24 1 q34) rfl
   let q43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q16 24 RankCircuits.Cash.Proof.eps)
   have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 12 12 q34) rfl
   let q46 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q16 12 RankCircuits.Cash.Proof.eps)
   have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 6 6 q34) rfl
   let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q16 6 RankCircuits.Cash.Proof.eps)
   have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 3 3 q34) rfl
   let q52 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q16 3 RankCircuits.Cash.Proof.eps)
   have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 2 1 q34) rfl
   let q55 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q16 2 RankCircuits.Cash.Proof.eps)
   have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q16 _ _ _ 1 1 q34) rfl
   have q58 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q3)
   have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q65 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q64
   have q66 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps))
   have q67 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q65 q66
   have q69 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ q5) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
   have q70 := RankCircuits.Cash.L.negD _ _ 1 q64 (RankCircuits.Cash.L.packD _ _ q69)
   have q72 := fun (q63 : q3 ≤ 0) => have q68 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q67 q63 :); have q71 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q68) q70 :);
     (RankCircuits.Cash.L.botD _ q71 :)
   have q73 := fun (q57 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q16 1 RankCircuits.Cash.Proof.eps)) 6) => have q62 := (fun (q59 : 0 < q3⁻¹) =>
     have q60 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q3 q3 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3)
     (@RankCircuits.Cash.Proof.normAtom ℝ _ q3) (@RankCircuits.Cash.Proof.normAtom ℝ _ q16)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _))
     (@RankCircuits.Cash.Proof.azr ℝ _ _)) q59 :); have q61 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q60) q57 :); (RankCircuits.Cash.L.botD _ q61 :) :); (Or.elim (And.left (And.right q58)) q62 q72 :)
   have q75 := fun (q54 : RankCircuits.Cash.L.D q55 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q56 _ _ _ (RankCircuits.Cash.L.refute _ _ q73) (RankCircuits.Cash.L.refute _ _ q73) q54 rfl
   have q77 := fun (q51 : RankCircuits.Cash.L.D q52 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q53 _ _ _ (RankCircuits.Cash.L.refute _ _ q75) (RankCircuits.Cash.L.refute _ _ q73) q51 rfl
   have q79 := fun (q48 : RankCircuits.Cash.L.D q49 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q50 _ _ _ (RankCircuits.Cash.L.refute _ _ q77) (RankCircuits.Cash.L.refute _ _ q77) q48 rfl
   have q81 := fun (q45 : RankCircuits.Cash.L.D q46 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q47 _ _ _ (RankCircuits.Cash.L.refute _ _ q79) (RankCircuits.Cash.L.refute _ _ q79) q45 rfl
   have q83 := fun (q42 : RankCircuits.Cash.L.D q43 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q44 _ _ _ (RankCircuits.Cash.L.refute _ _ q81) (RankCircuits.Cash.L.refute _ _ q81) q42 rfl
   have q85 := fun (q39 : RankCircuits.Cash.L.D q40 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _ (RankCircuits.Cash.L.refute _ _ q83) (RankCircuits.Cash.L.refute _ _ q73) q39 rfl
   have q87 := fun (q36 : RankCircuits.Cash.L.D q37 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q85) (RankCircuits.Cash.L.refute _ _ q85) q36 rfl
   have q89 := fun (q33 : RankCircuits.Cash.L.D q26 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ _ _ (RankCircuits.Cash.L.refute _ _ q87) (RankCircuits.Cash.L.refute _ _ q87) q33 rfl
   have q90 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
   have q91 := RankCircuits.Cash.L.negD _ _ 1 q31 (RankCircuits.Cash.L.packD _ _ q90)
   have q93 := fun (q28 : RankCircuits.Cash.L.D q29 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q30 (RankCircuits.Cash.L.linkNeg _ _ _ q11 q31) q32 (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 2 _ _
     (RankCircuits.Cash.L.refute _ _ q89) q91 q28 (@RankCircuits.Cash.L.topD ℝ _ _) rfl
   have q95 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q21
   let q97 := RankCircuits.Cash.Proof.pre q3 100 RankCircuits.Cash.Proof.eps
   let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q97
   have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 50 50 q34) rfl
   let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 50 RankCircuits.Cash.Proof.eps)
   have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 25 25 q34) rfl
   let q104 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 25 RankCircuits.Cash.Proof.eps)
   have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 24 1 q34) rfl
   let q107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 24 RankCircuits.Cash.Proof.eps)
   have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 12 12 q34) rfl
   let q110 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 12 RankCircuits.Cash.Proof.eps)
   have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 6 6 q34) rfl
   let q113 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 6 RankCircuits.Cash.Proof.eps)
   have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 3 3 q34) rfl
   let q116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 3 RankCircuits.Cash.Proof.eps)
   have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 1 q34) rfl
   let q119 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)
   have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q34) rfl
   have q122 := fun (q118 : RankCircuits.Cash.L.D q119 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q120 1 1 _ (RankCircuits.Cash.L.packD _ _ q69) (RankCircuits.Cash.L.packD _ _ q69) q118 rfl
   have q124 := fun (q115 : RankCircuits.Cash.L.D q116 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q117 _ 1 _ (RankCircuits.Cash.L.refute _ _ q122) (RankCircuits.Cash.L.packD _ _ q69) q115 rfl
   have q126 := fun (q112 : RankCircuits.Cash.L.D q113 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q114 _ _ _ (RankCircuits.Cash.L.refute _ _ q124) (RankCircuits.Cash.L.refute _ _ q124) q112 rfl
   have q128 := fun (q109 : RankCircuits.Cash.L.D q110 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q111 _ _ _ (RankCircuits.Cash.L.refute _ _ q126) (RankCircuits.Cash.L.refute _ _ q126) q109 rfl
   have q130 := fun (q106 : RankCircuits.Cash.L.D q107 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q108 _ _ _ (RankCircuits.Cash.L.refute _ _ q128) (RankCircuits.Cash.L.refute _ _ q128) q106 rfl
   have q132 := fun (q103 : RankCircuits.Cash.L.D q104 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q105 _ 1 _ (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.packD _ _ q69) q103 rfl
   have q134 := fun (q100 : RankCircuits.Cash.L.D q101 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q102 _ _ _ (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.refute _ _ q132) q100 rfl
   have q136 := fun (q96 : RankCircuits.Cash.L.D q98 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q99 _ _ _ (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q134) q96 rfl
   have q137 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q3 2 q119 _ q116 (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q119 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _
     (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3)) q120) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q117) q114
   have q138 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q137 q111
   have q139 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q138 q108
   have q140 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q139 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q105
   have q141 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q140 q102
   have q142 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q141 q99
   have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q144 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q142 q143) (@RankCircuits.Cash.Proof.ajs ℝ _ q21 _)
   have q146 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q147 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q148 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q146 q147 q148
   have q151 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q152 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q143 q151 q148
   have q153 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q98
   have q154 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q146 (@RankCircuits.Cash.Proof.azl ℝ q5 q21)
   let q155 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q98) 1 RankCircuits.Cash.Proof.eps
   have q156 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q155 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q157 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q21) 1 RankCircuits.Cash.Proof.eps
   let q158 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q157
   have q159 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q156 (@RankCircuits.Cash.Proof.azl ℝ q5 q158)
   have q160 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q155 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q161 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q157 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q162 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q160 q161 q148
   let q163 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q155
   let q164 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q157
   let q165 := RankCircuits.Cash.Proof.node q163 q164
   have q166 := RankCircuits.Cash.L.negD _ _ _ q162 (@RankCircuits.Cash.L.topD ℝ q5 q165)
   have q171 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q16 1 _ q55 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q16 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q16)) q56)
     (@RankCircuits.Cash.Proof.normAtom ℝ q5 q16) q53
   have q172 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q171 q50
   have q173 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q172 q47
   have q174 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q173 q44
   have q175 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q174 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q16) q41
   have q176 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q175 q38
   have q177 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q176 q35
   have q178 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q26
   have q179 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q177 q178
   have q180 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q179 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) q27
   have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q182 := @RankCircuits.Cash.Proof.both ℝ _ q19 q21 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q20) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q181 q147 q148
   have q183 := RankCircuits.Cash.Proof.normNeg ((1 + t e) * q2) _ _ q180 q182
   have q184 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (T.w i)) q183 (@RankCircuits.Cash.Proof.ajs ℝ _ q7 _)
   have q185 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q184 (@side_upper e Z T i)
   have q186 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q187 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q188 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q20) q19 q21 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q187 q151 q148
   have q189 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q188 q186 q148
   have q190 := RankCircuits.Cash.L.negD _ _ 5 q189 (RankCircuits.Cash.L.packD _ _ q185)
   have q191 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q192 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q182 q191 q148
   have q193 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q22
   have q194 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q188 (@RankCircuits.Cash.Proof.azl ℝ q5 q7)
   let q195 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q22) 1 RankCircuits.Cash.Proof.eps
   have q196 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q195 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q197 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q196 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
   let q198 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q195
   let q199 := RankCircuits.Cash.Proof.node q9 q198
   have q202 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q203 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q31 q191 q148
   have q204 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q7 _
     (@RankCircuits.Cash.Proof.normAtom ℝ q5 (T.w i)) q186) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (And.right (@range e Z T i))
   have q205 := RankCircuits.Cash.L.negD _ _ 5 q203 (RankCircuits.Cash.L.packD _ _ q204)
   have q208 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q211 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q104
   have q212 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q101
   let q213 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q104) 1 RankCircuits.Cash.Proof.eps
   have q214 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q213 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q215 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q213 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q216 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q101) 1 RankCircuits.Cash.Proof.eps
   let q217 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q216
   have q218 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q215 (@RankCircuits.Cash.Proof.azr ℝ q5 q217)
   have q219 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q211 q212 q102 q214 q218
   have q220 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q219)
   have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q216) (@Eq.refl Bool true)
   have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q213) (@Eq.refl Bool true)
   have q223 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q216) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q213)
   have q224 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q221 q222 q223
   have q230 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q49
   have q231 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q46
   let q232 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q49) 1 RankCircuits.Cash.Proof.eps
   have q233 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q232 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q234 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q232 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q235 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q46) 1 RankCircuits.Cash.Proof.eps
   let q236 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q235
   have q237 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q234 (@RankCircuits.Cash.Proof.azr ℝ q5 q236)
   have q238 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q230 q231 q47 q233 q237
   have q239 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q238)
   have q240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q235) (@Eq.refl Bool true)
   have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q232) (@Eq.refl Bool true)
   have q242 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q235) (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q232)
   have q243 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q240 q241 q242
   have q244 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q52
   let q245 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q52) 1 RankCircuits.Cash.Proof.eps
   have q246 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q245 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q245 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q248 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q232)
   have q249 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q247 q248
   have q250 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q244 q230 q50 q246 q249
   have q251 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q250)
   have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q232) rfl
   have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q245) (@Eq.refl Bool true)
   have q254 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q232) (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q245)
   have q255 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q252 q253 q254
   have q256 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q239 q243) (RankCircuits.Cash.Proof.heqMul _ _ _ q251 q255) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q232 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q259 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q116) 1 RankCircuits.Cash.Proof.eps
   let q260 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q259
   let q261 := RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps
   let q262 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q119) 1 RankCircuits.Cash.Proof.eps
   let q263 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q260 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q261)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q262)
   have q264 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q119
   have q265 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q116
   have q266 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q3)
   have q267 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q266
   let q268 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q262
   let q269 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q261
   have q270 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q262 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q271 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q261 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q272 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q271 (@RankCircuits.Cash.Proof.azr ℝ q5 q260)
   have q273 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q272 q270 (@RankCircuits.Cash.Proof.azr ℝ q5 q260)
   have q274 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q264 q267 q265 q117 (@RankCircuits.Cash.Proof.ajs ℝ q5 q268 q269) q273
   have q275 := @RankCircuits.Cash.L.weaken ℝ _ q116 1 3 rfl (RankCircuits.Cash.L.refute _ _ q124)
   have q277 := fun (q258 : RankCircuits.Cash.L.D q263 3) => RankCircuits.Cash.L.orClash _ _ _ _ q274 q275 q258
   have q278 := @RankCircuits.Cash.L.unpackD ℝ q5 q263 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q277)
   have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q262) rfl
   have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q259) (@Eq.refl Bool true)
   have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q261) rfl
   let q282 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q259
   let q283 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q261
   have q284 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q280 q281 (@RankCircuits.Cash.Proof.aj ℝ q5 q282 q283)
   let q285 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q262
   have q286 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q282 q283) q285
   have q287 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q284 q279 q286
   have q288 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q37
   let q289 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q37) 1 RankCircuits.Cash.Proof.eps
   have q290 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q289 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q291 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q289 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q292 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q26) 1 RankCircuits.Cash.Proof.eps
   let q293 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q292
   have q294 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q291 (@RankCircuits.Cash.Proof.azr ℝ q5 q293)
   have q295 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q288 q30 q35 q290 q294
   have q296 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q295)
   have q297 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
   have q298 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q43
   have q299 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q235 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q300 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q235 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q301 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q43) 1 RankCircuits.Cash.Proof.eps
   let q302 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q301
   have q303 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q300 (@RankCircuits.Cash.Proof.azl ℝ q5 q302)
   have q304 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q231 q298 q44 q299 q303
   have q305 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q301 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q306 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q300 q305 q148
   have q307 := RankCircuits.Cash.L.negD _ _ 4 q306 (RankCircuits.Cash.L.packD _ _ q304)
   have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q235) rfl
   have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q301) rfl
   let q310 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q301
   have q311 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q308 q309 (@RankCircuits.Cash.Proof.aj ℝ q5 q236 q310)
   have q312 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q311 q307
   have q313 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q236 q310) RankCircuits.Cash.Proof.Kind.eq q312
   have q314 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q235) rfl
   have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q301) rfl
   let q316 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q235
   let q317 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q301
   have q318 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q314 q315 (@RankCircuits.Cash.Proof.aj ℝ q5 q316 q317)
   have q319 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q296 (RankCircuits.Cash.Proof.heqMul _ _ _ q313 q318) (@RankCircuits.Cash.Proof.left0 ℝ _ q293 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q316 q317 q293 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q293 q317) (@RankCircuits.Cash.Proof.aj ℝ _ q316 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q320 := RankCircuits.Cash.Proof.node q283 q317
   have q321 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q283 q317) (@RankCircuits.Cash.Proof.aj ℝ q5 q293 q320)
   let q322 := RankCircuits.Cash.Proof.node q293 q320
   have q323 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q321 (@RankCircuits.Cash.Proof.aj ℝ q5 q282 q322)
   let q324 := RankCircuits.Cash.Proof.node q282 q322
   have q325 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q323 (@RankCircuits.Cash.Proof.aj ℝ q5 q316 q324)
   let q326 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q289
   let q327 := RankCircuits.Cash.Proof.node q326 q285
   have q328 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q316 q324) q327
   have q329 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q325 (@RankCircuits.Cash.Proof.ajs ℝ q5 q285 q326) q328
   have q330 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q278 q287) q319 q329
   have q336 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q216 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q337 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q216 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q338 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q216
   have q339 := @RankCircuits.Cash.Proof.left0 ℝ _ q338 q163 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q216) RankCircuits.Cash.Proof.z q163 q337 (@RankCircuits.Cash.Proof.azl ℝ q5 q163)
   have q340 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q212 q153 q99 q336 q339
   have q341 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q337 q160 q148
   have q342 := RankCircuits.Cash.L.negD _ _ 4 q341 (RankCircuits.Cash.L.packD _ _ q340)
   have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q216) rfl
   have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q155) rfl
   let q345 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q155
   have q346 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q343 q344 (@RankCircuits.Cash.Proof.aj ℝ q5 q217 q345)
   have q347 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q346 q342
   have q348 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q217 q345) RankCircuits.Cash.Proof.Kind.eq q347
   have q349 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q216) rfl
   have q350 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q155) rfl
   have q351 := @RankCircuits.Cash.Proof.mulL ℝ _ q217 q345 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q338 q163 (RankCircuits.Cash.Proof.node q338 q163) q349 q350 (@RankCircuits.Cash.Proof.aj ℝ q5 q338 q163)
   let q354 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q245
   let q355 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q55) 1 RankCircuits.Cash.Proof.eps
   let q356 := RankCircuits.Cash.Proof.pre (Real.log q16) 1 RankCircuits.Cash.Proof.eps
   let q357 := RankCircuits.Cash.Proof.node q354 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q355) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q356))
   have q358 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q55
   have q359 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q16)
   have q360 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q16) q359
   let q361 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q355
   let q362 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q356
   have q363 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q355 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q364 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q356 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q365 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q355) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q356) q361 q362 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q363 q364 q148
   have q366 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q365 (@RankCircuits.Cash.Proof.azr ℝ q5 q354)
   have q367 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q358 q360 q244 q53 (@RankCircuits.Cash.Proof.aj ℝ q5 q361 q362) q366
   have q368 := @RankCircuits.Cash.L.weaken ℝ _ q52 1 3 rfl (RankCircuits.Cash.L.refute _ _ q77)
   have q370 := fun (q353 : RankCircuits.Cash.L.D q357 3) => RankCircuits.Cash.L.orClash _ _ _ _ q367 q368 q353
   have q371 := @RankCircuits.Cash.L.unpackD ℝ q5 q357 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q370)
   have q372 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q245) rfl
   have q373 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q355) (@Eq.refl Bool true)
   have q374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q356) rfl
   let q375 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q355
   let q376 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q356
   have q377 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q373 q374 (@RankCircuits.Cash.Proof.aj ℝ q5 q375 q376)
   let q378 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q245
   have q379 := @RankCircuits.Cash.Proof.aj ℝ q5 q378 (RankCircuits.Cash.Proof.node q375 q376)
   have q380 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q372 q377 q379
   let q382 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q107) 1 RankCircuits.Cash.Proof.eps
   let q383 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q382
   let q384 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q269 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q213)) q383
   have q385 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q107
   have q386 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q382 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q387 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q213
   have q388 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q271 (@RankCircuits.Cash.Proof.azl ℝ q5 q387)
   have q389 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q388 q386 (@RankCircuits.Cash.Proof.azr ℝ q5 q387)
   have q390 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q385 q267 q211 q105 (@RankCircuits.Cash.Proof.ajs ℝ q5 q383 q269) q389
   have q391 := @RankCircuits.Cash.L.weaken ℝ _ q104 1 3 rfl (RankCircuits.Cash.L.refute _ _ q132)
   have q392 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q382 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q393 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q261 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q394 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q213 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q395 := @RankCircuits.Cash.Proof.both ℝ _ q269 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q213) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q261) q387 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q393 q394 q148
   have q396 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q395 q392 q148
   have q398 := fun (q381 : RankCircuits.Cash.L.D q384 3) => RankCircuits.Cash.L.orClash _ _ _ _ q390 q391 (RankCircuits.Cash.L.negD _ _ _ q396 q381)
   have q399 := @RankCircuits.Cash.L.unpackD ℝ q5 q384 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q398)
   have q400 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q382) rfl
   have q401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q261) rfl
   have q402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q213) rfl
   let q403 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q261
   let q404 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q213
   have q405 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q401 q402 (@RankCircuits.Cash.Proof.aj ℝ q5 q403 q404)
   let q406 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q382
   have q407 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q403 q404) q406
   have q408 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q405 q400 q407
   have q409 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q371 q380) (RankCircuits.Cash.Proof.heqMul _ _ _ q399 q408) (@RankCircuits.Cash.Proof.both ℝ _ q378 _ _ q406 _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q403 q404 q378 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q378 q404) (@RankCircuits.Cash.Proof.aj ℝ _ q403 _)) (@RankCircuits.Cash.Proof.left1 ℝ _ q375 q376 q406 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q376 q406) (@RankCircuits.Cash.Proof.aj ℝ _ q375 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q410 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q113
   have q411 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q110
   let q412 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q113) 1 RankCircuits.Cash.Proof.eps
   have q413 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q412 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q414 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q412 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q415 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q110) 1 RankCircuits.Cash.Proof.eps
   let q416 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q415
   have q417 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q414 (@RankCircuits.Cash.Proof.azr ℝ q5 q416)
   have q418 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q410 q411 q111 q413 q417
   have q419 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q418)
   have q420 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q415) (@Eq.refl Bool true)
   have q421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q412) (@Eq.refl Bool true)
   let q422 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q415
   let q423 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q412
   have q424 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q420 q421 (@RankCircuits.Cash.Proof.aj ℝ q5 q422 q423)
   have q425 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q409 (RankCircuits.Cash.Proof.heqMul _ _ _ q419 q424) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q422 q423 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q403 _ q422 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q422) (@RankCircuits.Cash.Proof.aj ℝ _ q403 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q423) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q426 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q378 q404) q422
   let q427 := RankCircuits.Cash.Proof.node q403 q426
   let q428 := RankCircuits.Cash.Proof.node q158 q375
   let q429 := RankCircuits.Cash.Proof.node q376 q406
   have q430 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q158 q375) (@RankCircuits.Cash.Proof.aj ℝ q5 q428 q429)
   let q431 := RankCircuits.Cash.Proof.node q428 q429
   have q432 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q430 (@RankCircuits.Cash.Proof.aj ℝ q5 q423 q431)
   have q433 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q338 q427) (RankCircuits.Cash.Proof.node q423 q431)
   have q434 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q338 q427) q432 q433
   have q436 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q261 (⟨0, 32, 0⟩) (⟨0, 4, 0⟩) (⟨0, 36, 0⟩) rfl
   let q437 := RankCircuits.Cash.Proof.leaf ⟨0, 36, 0⟩ q261
   have q438 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q436 (@RankCircuits.Cash.Proof.aj ℝ q5 q437 q317)
   let q439 := RankCircuits.Cash.Proof.node q437 q317
   have q440 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q438 (@RankCircuits.Cash.Proof.aj ℝ q5 q293 q439)
   let q441 := RankCircuits.Cash.Proof.node q293 q439
   have q442 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q440 (@RankCircuits.Cash.Proof.aj ℝ q5 q282 q441)
   let q443 := RankCircuits.Cash.Proof.node q282 q441
   have q444 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q442 (@RankCircuits.Cash.Proof.aj ℝ q5 q443 q426)
   let q445 := RankCircuits.Cash.Proof.node q338 q316
   let q446 := RankCircuits.Cash.Proof.node q443 q426
   have q447 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q316 q338) q444 (@RankCircuits.Cash.Proof.aj ℝ q5 q445 q446)
   let q448 := RankCircuits.Cash.Proof.node q423 q327
   have q449 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q327 q423) (@RankCircuits.Cash.Proof.aj ℝ q5 q448 q431)
   let q450 := RankCircuits.Cash.Proof.node q448 q431
   have q451 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q445 q446) q450
   have q452 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q447 q449 q451
   have q454 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q245 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q455 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q213 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q456 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q245) (RankCircuits.Cash.Proof.leaf
     ⟨0, 4, 0⟩ q213) q378 q404 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q454 q455 q148
   have q457 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q456 (@RankCircuits.Cash.Proof.azl ℝ q5 q422)
   have q458 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q457 (@RankCircuits.Cash.Proof.aj ℝ q5 q198 q422)
   let q459 := RankCircuits.Cash.Proof.node q198 q422
   have q460 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q458 (@RankCircuits.Cash.Proof.aj ℝ q5 q443 q459)
   have q461 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q235 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q462 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q216 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q463 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q216) q9 q338 RankCircuits.Cash.Proof.z q9 q462 (@RankCircuits.Cash.Proof.azl ℝ q5 q9)
   have q464 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q463 q461 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
   let q465 := RankCircuits.Cash.Proof.node q443 q459
   have q466 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q464 q460 (@RankCircuits.Cash.Proof.aj ℝ q5 q9 q465)
   have q467 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q9 q465) q450
   have q468 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q466 q467
   have q470 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q259 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q471 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q259 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q472 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q412)
   have q473 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q471 q472
   have q474 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q265 q410 q114 q470 q473
   have q475 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q412 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q476 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q259) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q412) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q259) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q412) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q471 q475 q148
   have q477 := RankCircuits.Cash.L.negD _ _ 4 q476 (RankCircuits.Cash.L.packD _ _ q474)
   have q478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q259) rfl
   have q479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q412) rfl
   let q480 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q412
   have q481 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q478 q479 (@RankCircuits.Cash.Proof.aj ℝ q5 q260 q480)
   have q482 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q481 q477
   have q483 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q260 q480) RankCircuits.Cash.Proof.Kind.eq q482
   have q484 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q259) rfl
   have q485 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q412) rfl
   let q486 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q259
   let q487 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q412
   have q488 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q484 q485 (@RankCircuits.Cash.Proof.aj ℝ q5 q486 q487)
   let q490 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q40) 1 RankCircuits.Cash.Proof.eps
   let q491 := RankCircuits.Cash.Proof.node q302 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q490) q362)
   have q492 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q40
   have q493 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q301 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q494 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q490
   have q495 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q364 (@RankCircuits.Cash.Proof.azr ℝ q5 q494)
   have q496 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q493 q495 (@RankCircuits.Cash.Proof.azl ℝ q5 q494)
   have q497 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q298 q360 q492 q41 (@RankCircuits.Cash.Proof.aj ℝ q5 q302 q362) q496
   have q498 := @RankCircuits.Cash.L.weaken ℝ _ q40 1 3 rfl (RankCircuits.Cash.L.refute _ _ q85)
   have q499 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q490 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q500 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q356 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q501 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q499 q500 q148
   have q502 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q305 q501 q148
   have q504 := fun (q489 : RankCircuits.Cash.L.D q491 3) => RankCircuits.Cash.L.orClash _ _ _ _ q497 q498 (RankCircuits.Cash.L.negD _ _ _ q502 q489)
   have q505 := @RankCircuits.Cash.L.unpackD ℝ q5 q491 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q504)
   have q506 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q301) rfl
   have q507 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q490) rfl
   have q508 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q356) rfl
   have q509 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q507 q508 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q510 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q301
   let q511 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q356
   have q512 := @RankCircuits.Cash.Proof.aj ℝ q5 q510 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q490) q511)
   have q513 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q506 q509 q512
   have q514 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q483 q488) (RankCircuits.Cash.Proof.heqMul _ _ _ q505 q513) (@RankCircuits.Cash.Proof.both ℝ _ q486 q487 q510 _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q486 q510) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q511 q487 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q487 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q511)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q516 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q29) 1 RankCircuits.Cash.Proof.eps
   let q517 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q516
   have q518 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q29
   have q519 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q292 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q520 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q516
   have q521 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q519 (@RankCircuits.Cash.Proof.azl ℝ q5 q520)
   have q522 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q292 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q523 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q516 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q524 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q522 q523 q148
   have q526 := fun (q515 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q293 q517) 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q518 q30 q178 q521 _ _ 1 6 (@RankCircuits.Cash.L.topD ℝ q5 q29)
     (RankCircuits.Cash.L.refute _ _ q89) (RankCircuits.Cash.L.packD _ _ q90) (RankCircuits.Cash.L.negD _ _ _ q524 q515) (@Eq.refl Bool true)
   have q527 := RankCircuits.Cash.L.negD _ _ _ q524 (RankCircuits.Cash.L.refute _ _ q526)
   let q528 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q292
   have q529 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q528 q520) RankCircuits.Cash.Proof.Kind.gt q527
   have q530 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q514 q529 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q528 q520 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q486 q510 q528 _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q510 q528) (@RankCircuits.Cash.Proof.aj ℝ _ q486 _)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q511 q520 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q520) (@RankCircuits.Cash.Proof.aj ℝ _ _ q511))
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q531 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q490 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q532 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q490 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q533 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q289)
   have q534 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q532 q533
   have q535 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q492 q288 q38 q531 q534
   have q536 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q289 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q537 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q490) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q289) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q490) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q289) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q532 q536 q148
   have q538 := RankCircuits.Cash.L.negD _ _ 4 q537 (RankCircuits.Cash.L.packD _ _ q535)
   have q539 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q490) rfl
   have q540 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q289) (@Eq.refl Bool true)
   let q541 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q289
   have q542 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q539 q540 (@RankCircuits.Cash.Proof.aj ℝ q5 q494 q541)
   have q543 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q542 q538
   have q544 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q494 q541) RankCircuits.Cash.Proof.Kind.eq q543
   have q545 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q490) rfl
   have q546 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q289) rfl
   let q547 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q289
   have q548 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q490) q547
   have q549 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q545 q546 q548
   have q550 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q261 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q551 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q261 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q552 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q261) q268 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q261) RankCircuits.Cash.Proof.z q268 q551 (@RankCircuits.Cash.Proof.azl ℝ q5 q268)
   have q553 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q267 q264 q120 q550 q552
   have q554 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q262 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q555 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q551 q554 q148
   have q556 := RankCircuits.Cash.L.negD _ _ 4 q555 (RankCircuits.Cash.L.packD _ _ q553)
   have q557 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q261) rfl
   have q558 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q262) rfl
   have q559 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q557 q558 (@RankCircuits.Cash.Proof.aj ℝ _ q269 _)
   have q560 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q559 q556
   have q561 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q269 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q262)) RankCircuits.Cash.Proof.Kind.eq q560
   have q562 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q261) rfl
   have q563 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q262) rfl
   have q564 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q562 q563 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q565 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q544 q549) (RankCircuits.Cash.Proof.heqMul _ _ _ q561 q564) (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ q547 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q547 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q566 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q490 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q567 := @RankCircuits.Cash.Proof.left1 ℝ _ q487 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q490) (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q490) RankCircuits.Cash.Proof.z q487 q566 (@RankCircuits.Cash.Proof.azr ℝ q5 q487)
   have q568 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q567 (@RankCircuits.Cash.Proof.aj ℝ q5 q487 q520)
   let q569 := RankCircuits.Cash.Proof.node q487 q520
   let q570 := RankCircuits.Cash.Proof.node q547 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q262)
   have q571 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q568 (@RankCircuits.Cash.Proof.aj ℝ q5 q569 q570)
   let q572 := RankCircuits.Cash.Proof.node q569 q570
   have q573 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q571 (@RankCircuits.Cash.Proof.aj ℝ q5 q572 q511)
   let q574 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q261
   let q575 := RankCircuits.Cash.Proof.node q574 q510
   have q576 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q510 q574) (@RankCircuits.Cash.Proof.aj ℝ q5 q528 q575)
   let q577 := RankCircuits.Cash.Proof.node q528 q575
   have q578 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q576 (@RankCircuits.Cash.Proof.aj ℝ q5 q486 q577)
   have q579 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q486 q577) (RankCircuits.Cash.Proof.node q572 q511)
   have q580 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q578 q573 q579
   have q581 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q530 q565 q580
   let q583 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q195
   let q584 := RankCircuits.Cash.Proof.node q583 (RankCircuits.Cash.Proof.node q517 q164)
   have q589 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q356 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q590 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q356 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q591 := @RankCircuits.Cash.Proof.left1 ℝ _ q361 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q356) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q356) RankCircuits.Cash.Proof.z q361 q590 (@RankCircuits.Cash.Proof.azr ℝ q5 q361)
   have q592 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q360 q358 q56 q589 q591
   have q593 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q592)
   have q594 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q355) rfl
   have q595 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q356) rfl
   let q596 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q355
   let q597 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q356
   have q598 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q594 q595 (@RankCircuits.Cash.Proof.aj ℝ q5 q596 q597)
   let q599 := RankCircuits.Cash.Proof.node q164 q596
   have q600 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q164 q596) (@RankCircuits.Cash.Proof.aj ℝ q5 q599 q597)
   let q601 := RankCircuits.Cash.Proof.node q599 q597
   have q602 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q600 (@RankCircuits.Cash.Proof.aj ℝ q5 q517 q601)
   have q603 := @RankCircuits.Cash.Proof.aj ℝ q5 q583 (RankCircuits.Cash.Proof.node q517 q601)
   have q604 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q602 q603
   have q606 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q3))
   have q607 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q269 _ q266 q393)
     (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q362 _ q359 q500) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q606
   have q608 := RankCircuits.Cash.L.negD _ _ 4 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q269 q362 _ _ _ q271 q364 q148) (RankCircuits.Cash.L.packD _ _ q607)
   have q609 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q269 q362) RankCircuits.Cash.Proof.Kind.eq q608
   have q610 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q261) rfl
   have q611 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q356) rfl
   have q612 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q610 q611 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q613 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q415 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q614 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q415 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q615 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q415) q383 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q415) RankCircuits.Cash.Proof.z q383 q614 (@RankCircuits.Cash.Proof.azl ℝ q5 q383)
   have q616 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q411 q385 q108 q613 q615
   have q617 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q614 q392 q148
   have q618 := RankCircuits.Cash.L.negD _ _ 4 q617 (RankCircuits.Cash.L.packD _ _ q616)
   have q619 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q415) rfl
   have q620 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q382) rfl
   let q621 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q382
   have q622 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q619 q620 (@RankCircuits.Cash.Proof.aj ℝ q5 q416 q621)
   have q623 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q297 q622 q618
   have q624 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q416 q621) RankCircuits.Cash.Proof.Kind.eq q623
   have q625 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q415) rfl
   have q626 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q382) rfl
   let q627 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q415
   let q628 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q382
   have q629 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q625 q626 (@RankCircuits.Cash.Proof.aj ℝ q5 q627 q628)
   have q630 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q609 q612) (RankCircuits.Cash.Proof.heqMul _ _ _ q624 q629) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q627 q628 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q627) (@RankCircuits.Cash.Proof.aj ℝ _ _ q628) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q631 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q356 (⟨0, 64, 0⟩) (⟨100, 0, 0⟩) (⟨36, 0, 0⟩) rfl
   let q632 := RankCircuits.Cash.Proof.leaf ⟨36, 0, 0⟩ q356
   have q633 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q631 (@RankCircuits.Cash.Proof.aj ℝ q5 q632 q628)
   let q634 := RankCircuits.Cash.Proof.node q632 q628
   have q635 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q633 (@RankCircuits.Cash.Proof.aj ℝ q5 q599 q634)
   let q636 := RankCircuits.Cash.Proof.node q599 q634
   have q637 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q635 (@RankCircuits.Cash.Proof.aj ℝ q5 q517 q636)
   let q638 := RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ q261
   let q639 := RankCircuits.Cash.Proof.node q583 q627
   have q640 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q583 q627) (@RankCircuits.Cash.Proof.aj ℝ q5 q638 q639)
   have q641 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q638 q639) (RankCircuits.Cash.Proof.node q517 q636)
   have q642 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q640 q637 q641
   have q644 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q261 (⟨0, 64, 0⟩) (⟨100, 0, 0⟩) (⟨36, 0, 0⟩) rfl
   let q645 := RankCircuits.Cash.Proof.leaf ⟨36, 0, 0⟩ q261
   have q646 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q644 (@RankCircuits.Cash.Proof.aj ℝ q5 q645 q510)
   let q647 := RankCircuits.Cash.Proof.node q645 q510
   have q648 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q646 (@RankCircuits.Cash.Proof.aj ℝ q5 q528 q647)
   let q649 := RankCircuits.Cash.Proof.node q528 q647
   have q650 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q648 (@RankCircuits.Cash.Proof.aj ℝ q5 q486 q649)
   have q651 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q486 q649) q639
   have q652 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q650 q651
   have q653 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q516 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q654 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q653 (@RankCircuits.Cash.Proof.azr ℝ q5 q487)
   have q655 := @RankCircuits.Cash.Proof.left0 ℝ _ q569 q570 q517 q487 (RankCircuits.Cash.Proof.node q487 q570) q654 (@RankCircuits.Cash.Proof.aj ℝ q5 q487 q570)
   have q656 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q356 (⟨0, 4, 0⟩) (⟨36, 0, 0⟩) (⟨32, 0, 0⟩) rfl
   let q657 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q356
   have q658 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q656 (@RankCircuits.Cash.Proof.aj ℝ q5 q657 q628)
   let q659 := RankCircuits.Cash.Proof.node q657 q628
   have q660 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q658 (@RankCircuits.Cash.Proof.aj ℝ q5 q599 q659)
   have q661 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q487 q570) (RankCircuits.Cash.Proof.node q599 q659)
   have q662 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q655 q660 q661
   have q663 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q652 q662 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q665 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q259 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q666 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q261 (⟨0, 36, 0⟩) (⟨36, 0, 0⟩) rfl
   have q667 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q301 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q668 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q666 q667 q148
   have q669 := @RankCircuits.Cash.Proof.both ℝ _ q293 q439 q528 q647 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q522 q668 q148
   have q670 := @RankCircuits.Cash.Proof.both ℝ _ q282 q441 q486 q649 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q665 q669 q148
   have q671 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q415 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q672 := @RankCircuits.Cash.Proof.both ℝ _ q198 q422 q583 q627 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q196 q671 q148
   have q673 := @RankCircuits.Cash.Proof.both ℝ _ q443 q459 (RankCircuits.Cash.Proof.node q486 q649) q639 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q670 q672 q148
   have q674 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q673 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
   have q675 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q412 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q676 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q262 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q677 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q291 q676 q148
   have q678 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q675 q677 q148
   have q679 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q157 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q680 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q355 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q681 := @RankCircuits.Cash.Proof.both ℝ _ q158 q375 q164 q596 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q679 q680 q148
   have q682 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q356 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q683 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q382 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q684 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q682 q683 q148
   have q685 := @RankCircuits.Cash.Proof.both ℝ _ q428 q429 q599 q659 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q681 q684 q148
   have q686 := @RankCircuits.Cash.Proof.both ℝ _ q448 q431 (RankCircuits.Cash.Proof.node q487 q570) (RankCircuits.Cash.Proof.node q599 q659) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q678 q685 q148
   have q687 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q674 q686 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
   have q689 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q691 := fun (q1 : (¬q2 ≤ q3 ^ 100 :)) => have q145 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q144 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q150 := (RankCircuits.Cash.L.negD _ _ 1 q149
     (RankCircuits.Cash.L.packD _ _ q145) :); have q168 := (fun (q94 : RankCircuits.Cash.L.D q21 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q95 q153 q154 q159 _ _ 1 7 q94 (RankCircuits.Cash.L.refute _ _ q136)
     (RankCircuits.Cash.L.negD _ _ 2 q152 q150) q166 (@Eq.refl Bool true) :); have q170 := (fun (q15 : RankCircuits.Cash.L.D q22 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ _ _ (RankCircuits.Cash.L.refute _ _ q93)
     (RankCircuits.Cash.L.refute _ _ q168) q15 rfl :); have q201 := (fun (q14 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 q193 q194 q197 _ _ 5 _ q14 (RankCircuits.Cash.L.refute _ _ q170)
     (RankCircuits.Cash.L.negD _ _ 6 q192 q190) (@RankCircuits.Cash.L.topD ℝ q5 q199) (@Eq.refl Bool true) :); have q207 := (fun (q4 : RankCircuits.Cash.L.D q9 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 q11 q13
     (@RankCircuits.Cash.Proof.azr ℝ q5 q9) _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q201) q202 q205 q4 rfl :); have q209 := (RankCircuits.Cash.L.negD _ _ _ q208 (RankCircuits.Cash.L.refute _ _ q207) :);
     have q210 := (@RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) RankCircuits.Cash.Proof.Kind.ge q209 :); have q227 := (fun (q225 : RankCircuits.Cash.L.D q199 2) =>
     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 q193 q194 q197 _ _ 5 _ (@RankCircuits.Cash.L.topD ℝ q5 q7) (RankCircuits.Cash.L.refute _ _ q170) (RankCircuits.Cash.L.negD _ _ 6 q192 q190) q225 rfl :);
     have q228 := (@RankCircuits.Cash.L.unpackD ℝ q5 q199 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q227) :); have q229 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q220 q224) q228
     (@RankCircuits.Cash.Proof.both ℝ _ _ _ q9 q198 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q9) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q198) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
     have q257 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q229 q256 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     (@RankCircuits.Cash.Proof.left1 ℝ _ q198 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q198 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q333 := (fun (q331 : RankCircuits.Cash.L.D q165 5) =>
     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q95 q153 q154 q159 _ _ 1 6 (@RankCircuits.Cash.L.topD ℝ q5 q21) (RankCircuits.Cash.L.refute _ _ q136) (RankCircuits.Cash.L.negD _ _ 2 q152 q150)
     (@RankCircuits.Cash.L.negD ℝ _ q165 _ 5 q162 q331) rfl :); have q334 := (RankCircuits.Cash.L.negD _ _ _ q162 (RankCircuits.Cash.L.refute _ _ q333) :); have q335 := (@RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node
     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q155) q158) RankCircuits.Cash.Proof.Kind.gt q334 :); have q352 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q335 (RankCircuits.Cash.Proof.heqMul _ _ _ q348 q351)
     (@RankCircuits.Cash.Proof.left0 ℝ _ _ q158 _ q338 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q338 q163 _ _ q338 q156 (@RankCircuits.Cash.Proof.azr ℝ _ q338)) (@RankCircuits.Cash.Proof.aj ℝ _ q338 q158)) :);
     have q435 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q352 q425 q434 :);
     have q453 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q330 q435 q452 :);
     have q469 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q257 q453 q468 :); have q585 := (@RankCircuits.Cash.L.weaken ℝ _ q22 1 3 rfl (RankCircuits.Cash.L.refute _ _ q170) :);
     have q587 := (fun (q582 : RankCircuits.Cash.L.D q584 3) => RankCircuits.Cash.L.orClash _ _ _ _ (@RankCircuits.Cash.L.prodLinked ℝ _ _ q29 q21 q22 q520 q158 q583 _ q584 q518 q95 q193 q27 (@RankCircuits.Cash.Proof.aj ℝ _ q520 q158)
     (@RankCircuits.Cash.Proof.left1 ℝ _ q583 _ _ _ q583 (@RankCircuits.Cash.Proof.both ℝ _ q517 q164 q520 q158 _ _ _ q523 q161 q148) (@RankCircuits.Cash.Proof.azr ℝ _ q583))) q585 q582 :);
     have q588 := (@RankCircuits.Cash.L.unpackD ℝ q5 q584 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q587) :); have q605 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q588
     (RankCircuits.Cash.Proof.heqMul _ _ _ q593 q598) q604 :); have q643 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q605 q630 q642 :);
     have q664 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q581 q643 q663 :);
     have q688 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q469 q664 q687 :); have q690 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q210 q688 q689 :);
     (RankCircuits.Cash.Proof.hfalse q690 :)
   exact Classical.byContradiction q691)

set_option maxHeartbeats 4000000 in
theorem side_lower (i) : (1-e.s^40)*T.w i ≤ t e * T.side i := by
  have h : (T.n i:ℝ) * T.w i ≤ 2 * U e * (1+t e) + T.w i := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := T.w i
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := 2 * U e * (1 + t e)
     let q6 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q7 := q4 / q2
     let q8 : ℝ := Int.cast ⌈q7⌉
     let q9 := max q8 0
     let q10 := RankCircuits.Cash.Proof.pre q9 1 RankCircuits.Cash.Proof.eps
     have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q12 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q9) q11
     let q13 := RankCircuits.Cash.Proof.pre q8 1 RankCircuits.Cash.Proof.eps
     let q14 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10
     have q15 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13) q14
     have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q8) q12 q15
     have q18 := fun (q5 : q9 = q8) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q16 q5
     have q20 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q12 (@RankCircuits.Cash.Proof.azl ℝ q6 q14)
     have q22 := fun (q19 : q9 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q20 q19
     have q23 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ q6 q8 0)
     have q25 := And.left (@RankCircuits.Cash.Rules.max_rule ℝ q6 q8 0)
     have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q27 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13
     have q28 := @RankCircuits.Cash.Proof.normNeg ℝ _ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13) q27 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q8) q26
     let q29 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     have q30 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q9) q28 (@RankCircuits.Cash.Proof.aj ℝ q6 q29 q27)
     have q31 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q30 q25
     let q32 := RankCircuits.Cash.Proof.pre (U e) 1 RankCircuits.Cash.Proof.eps
     have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q32) rfl
     have q34 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q6 2) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (U e)) q33
     have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q32) rfl
     let q36 := RankCircuits.Cash.Proof.pre (t e) 1 RankCircuits.Cash.Proof.eps
     have q37 := RankCircuits.Cash.Proof.preL (U e) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q36)
     have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q37 rfl
     have q39 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q35 q38 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q40 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q34 (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q39
     let q41 := RankCircuits.Cash.Proof.pre q2⁻¹ 1 RankCircuits.Cash.Proof.eps
     have q42 := RankCircuits.Cash.Proof.preL (t e) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q41)
     have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (RankCircuits.Cash.Proof.preL (U e) _ _ _ 1 q42) (@Eq.refl Bool true)
     have q44 := RankCircuits.Cash.Proof.preL (U e) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q41)
     have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q44 rfl
     let q46 := RankCircuits.Cash.Proof.pre (U e) 1 (RankCircuits.Cash.Proof.pre (t e) 1 q41)
     let q47 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q46
     let q48 := RankCircuits.Cash.Proof.pre (U e) 1 q41
     let q49 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q48
     have q50 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q43 q45 (@RankCircuits.Cash.Proof.ajs ℝ q6 q47 q49)
     have q51 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q40 (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q2⁻¹)) q50
     have q52 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q6 q4 q2) q51
     have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q48 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q54 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q46 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q55 := @RankCircuits.Cash.Proof.azl ℝ q6 RankCircuits.Cash.Proof.z
     let q56 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q48
     let q57 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q46
     have q58 := @RankCircuits.Cash.Proof.both ℝ _ q49 q47 q56 q57 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q53 q54 q55
     have q59 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q8) (RankCircuits.Cash.Proof.normNeg _ _ _ q52 q58) (@RankCircuits.Cash.Proof.right1 ℝ _ q56 q57 _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q57) (@RankCircuits.Cash.Proof.aj ℝ _ q56 _))
     have q60 := @And.left (q7 ≤ Int.cast ⌈q7⌉) (Int.cast ⌈q7⌉ < q7 + 1) (RankCircuits.Cash.Rules.realCeil q7)
     have q61 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q59 q60
     have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q63 := @RankCircuits.Cash.Proof.left1 ℝ _ q29 q27 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13) RankCircuits.Cash.Proof.z q29 q62 (@RankCircuits.Cash.Proof.azr ℝ q6 q29)
     have q64 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q63 (@RankCircuits.Cash.Proof.aj ℝ q6 q29 q57)
     have q65 := @RankCircuits.Cash.Proof.aj ℝ q6 q56 (RankCircuits.Cash.Proof.node q29 q57)
     have q66 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q31 q61 (RankCircuits.Cash.Proof.right1 _ _ _ _ _ q64 q65)
     have q67 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q55
     have q68 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32)
     have q69 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (U e)) q67 q68
     have q70 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q69 (U_pos e)
     have q71 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl
     have q72 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
     have q73 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (t e)) q67 q72
     have q74 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q73 (t_pos e)
     have q75 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
     have q76 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q71 q74 q75
     have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q32) rfl
     have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
     have q79 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ q77 q78 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q80 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q70 q76 q79
     have q83 := fun (q81 : 0 < q2⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q2⁻¹))
       (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q55) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q81
     let q85 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
     have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q87 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q86
     let q88 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q85
     have q89 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q6) q87 (@RankCircuits.Cash.Proof.azl ℝ q6 q88)
     have q91 := fun (q84 : q2 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q89 q84
     have q92 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q6 q2)
     have q94 := @RankCircuits.Cash.Proof.azr ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q85)
     have q95 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q67 q94
     have q96 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q95 (@w_pos e Z T i)
     have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q99 := fun (q93 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q88) => have q98 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q93 q96 q97 :); (RankCircuits.Cash.Proof.hfalse q98 :)
     have q100 := Or.resolve_right (Or.imp q83 q91 (And.left (And.right q92))) q99
     have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL (U e) _ _ _ 1 q42) rfl
     have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
     have q103 := @RankCircuits.Cash.Proof.ajs ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48)
     have q104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q101 q102 q103
     have q105 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q80 q100 q104
     have q106 := @RankCircuits.Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl
     have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q48) (@Eq.refl Bool true)
     have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q46) (@Eq.refl Bool true)
     have q109 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q46) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q49 q47
       (RankCircuits.Cash.Proof.node q49 q47) q107 q108 (@RankCircuits.Cash.Proof.aj ℝ q6 q49 q47)
     have q110 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q105 q106 q109
     have q111 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q66 q110 (@RankCircuits.Cash.Proof.both ℝ _ q56 _ q49 q47 _ q29 q29 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q48 _ _
       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.left1 ℝ _ q29 q57 q47 _ q29 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q46 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ q6 q29)) (@RankCircuits.Cash.Proof.azl ℝ _ q29))
     have q112 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q114 := fun (q24 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q14) => have q113 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q24 q111 q112 :); (RankCircuits.Cash.Proof.hfalse q113 :)
     have q115 := Or.resolve_right (Or.imp q18 q22 (And.right q23)) q114
     have q118 := fun (q116 : q2 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q89 q116
     have q120 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q41)
     have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q120 rfl
     have q122 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q6 (q2⁻¹)) q121
     let q123 := RankCircuits.Cash.Proof.pre q2 1 q41
     have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q123 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q125 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q6) (RankCircuits.Cash.Proof.normNeg _ _ _ q122 q124) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have q127 := fun (q119 : q2 * q2⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q125 q119
     have q128 := Or.imp q118 q127 (And.right (And.right (And.right q92)))
     have q131 := fun (q129 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q88) => have q130 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q129 q96 q97 :); (RankCircuits.Cash.Proof.hfalse q130 :)
     have q132 := @RankCircuits.Cash.Proof.epsL ℝ q6 RankCircuits.Cash.Proof.eps
     have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q132 rfl
     have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q6 q123) (@Eq.refl Bool true)
     have q135 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q123)
     have q136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q133 q134 q135
     have q137 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q128 q131) q136
     have q138 := Eq.trans (RankCircuits.Cash.Rules.realNCeil q7) (@Eq.trans ℝ _ q9 q29 (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ q6 q9))
     have q139 := @RankCircuits.Cash.Proof.preR ℝ _ q2 q10 RankCircuits.Cash.Proof.eps q10 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q10)
     have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q139 (@Eq.refl Bool true)
     have q141 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q138 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) q140
     have q142 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q40 (@RankCircuits.Cash.Proof.normAtom ℝ q6 q2) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 (RankCircuits.Cash.Proof.pre (U e) 1 q36) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q144 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q32 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q145 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q143 q144 q55
     have q146 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q86 q145 q55
     have q147 := RankCircuits.Cash.Proof.normSub (Nat.cast (n T i) * q2) _ _ _ _ q141 (RankCircuits.Cash.Proof.normNeg _ _ _ q142 q146) (@RankCircuits.Cash.Proof.right1 ℝ _ q88 _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q88 _))
     have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q120 rfl
     have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (RankCircuits.Cash.Proof.preL (U e) _ _ _ 1 q42) rfl
     have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q44 rfl
     have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preL ℝ _ q2 q10 q41 _ 1 (@RankCircuits.Cash.Proof.preL ℝ _ q9 _ q41 q41 1 (@RankCircuits.Cash.Proof.epsL ℝ q6 q41))) rfl
     let q153 := RankCircuits.Cash.Proof.pre q2 1 (RankCircuits.Cash.Proof.pre q9 1 q41)
     let q154 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q153
     have q155 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q152 q151 (@RankCircuits.Cash.Proof.ajs ℝ q6 q154 q56)
     let q156 := RankCircuits.Cash.Proof.node q56 q154
     have q157 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q150 q155 (@RankCircuits.Cash.Proof.ajs ℝ q6 q57 q156)
     let q158 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q123
     have q159 := @RankCircuits.Cash.Proof.aj ℝ q6 q158 (RankCircuits.Cash.Proof.node q156 q57)
     have q160 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q149 q157 q159
     have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q6 q10) (@Eq.refl Bool true)
     have q163 := RankCircuits.Cash.Proof.preR q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q6 q41)
     have q164 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preL q2 _ _ _ 1 q163) (@Eq.refl Bool true)
     let q165 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q153
     have q166 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q162 q164 (@RankCircuits.Cash.Proof.ajs ℝ q6 q29 q165)
     have q167 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q128 q131) q166
     have q168 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ q7 _ _ _ _ q52 (@RankCircuits.Cash.Proof.normOne ℝ q6) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q28
       (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q27 _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q49 q47 q27 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q47 q27) (@RankCircuits.Cash.Proof.aj ℝ _ q49 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have q169 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q168 (And.right (RankCircuits.Cash.Rules.realCeil q7))
     let q170 := RankCircuits.Cash.Proof.node q29 q27
     have q171 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q6 q29 q27) (@RankCircuits.Cash.Proof.aj ℝ q6 q170 q47)
     let q172 := RankCircuits.Cash.Proof.node q49 q165
     let q173 := RankCircuits.Cash.Proof.node q170 q47
     have q174 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q6 q165 q49) q171 (@RankCircuits.Cash.Proof.aj ℝ q6 q172 q173)
     have q175 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q172 q173)
     have q176 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q174 q175
     have q177 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q167 q169 q176
     have q178 := @RankCircuits.Cash.Proof.ajs ℝ q6 q158 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q48 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q180 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q153 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q181 := @RankCircuits.Cash.Proof.both ℝ _ q56 q154 q49 q165 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q179 q180 q55
     have q182 := @RankCircuits.Cash.Proof.cLeaf ℝ q6 q46 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q183 := @RankCircuits.Cash.Proof.right1 ℝ _ q170 q47 q57 RankCircuits.Cash.Proof.z q170 q182 (@RankCircuits.Cash.Proof.azr ℝ q6 q170)
     have q184 := @RankCircuits.Cash.Proof.both ℝ _ q156 q57 q172 q173 RankCircuits.Cash.Proof.z q170 q170 q181 q183 (@RankCircuits.Cash.Proof.azl ℝ q6 q170)
     have q185 := @RankCircuits.Cash.Proof.aj ℝ q6 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q158) q170
     have q186 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q178 q184 q185
     have q190 := fun (q1 : ¬Nat.cast (n T i) * q2 ≤ q4 + q2) => have q148 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q147 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q161 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q148 q100 q160 :); have q187 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q161 q177 q186 :);
       have q188 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q137 q187 (@RankCircuits.Cash.Proof.right0 ℝ _ _ q170 _ _ q170 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q158 _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q124 q55) (@RankCircuits.Cash.Proof.azl ℝ q6 q170)) :); have q189 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q115 q188
       (@RankCircuits.Cash.Proof.both ℝ _ q14 _ q29 q27 _ _ _ q112 q26 q55) :); (RankCircuits.Cash.Proof.hfalse q189 :)
     exact Classical.byContradiction q190)
  rw [side, ← mul_div_assoc, le_div_iff₀ (by exact_mod_cast T.n_pos i), mul_assoc,
    mul_comm (T.w i)]
  refine (mul_le_mul_of_nonneg_left h (by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := e.s
                                           let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                           let q5 := RankCircuits.Cash.Proof.pre q2 40 RankCircuits.Cash.Proof.eps
                                           let q6 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)) 1 RankCircuits.Cash.Proof.eps
                                           let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                           have q8 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                           have q9 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                           have q10 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                           have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q10) rfl
                                           have q12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q2 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2)) q11
                                           have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 2 2 q10) rfl
                                           have q14 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q13
                                           have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 4 1 q10) rfl
                                           have q16 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q15
                                           have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 5 5 q10) rfl
                                           have q18 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q16 q17
                                           have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 10 10 q10) rfl
                                           have q20 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q18 q19
                                           have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 20 20 q10) rfl
                                           have q22 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q20 q21
                                           have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q22 q23) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                           have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q27 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                           have q28 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q25 q26 q27
                                           have q29 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) (RankCircuits.Cash.Proof.normNeg _ _ _ q24 q28) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                           have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q32 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q31 q23 q27
                                           have q37 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                           have q38 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                           have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q40 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                           have q41 := RankCircuits.Cash.L.log2Upper _ _ q38 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q39 q40)
                                           have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q10 rfl
                                           have q43 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                           have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q43 rfl
                                           have q45 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q42 q44 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                           have q46 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q37 q45 (RankCircuits.Cash.L.packD _ _ q41)
                                           have q47 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                             ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q46
                                           have q48 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨427504694996232486039, 0, 11160624999⟩) rfl
                                           have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 11160624999⟩) (⟨427504694996232486039, 0, 11160624999⟩) q10 rfl
                                           have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 11160624999⟩) (⟨0, 986814232044960, 17856⟩) q43 rfl
                                           have q51 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q49 q50 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                           have q52 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q47 q48 q51
                                           have q53 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 17856⟩) rfl
                                           have q54 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                           have q55 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                           have q56 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15625, 0, 0⟩) rfl
                                           have q57 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                           have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q57 rfl
                                           have q59 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                           have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q59 (@Eq.refl Bool true)
                                           have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                           have q62 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                           have q63 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q38 q54 q55 q56 q58 q60 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q61 q62) (@Eq.refl Bool true)
                                           have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q43 rfl
                                           have q65 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                           have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q65 (@Eq.refl Bool true)
                                           have q67 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                             (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                           have q68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q66 q64 q67
                                           have q69 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q53 q68 (RankCircuits.Cash.L.packD _ _ q63)
                                           have q70 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                             (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre
                                             (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q69
                                           have q71 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨40, 0, 0⟩) rfl
                                           have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨40, 0, 0⟩) (⟨0, 9951040, 17856⟩) q43 rfl
                                           have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) (⟨40, 0, 0⟩) q65 rfl
                                           have q74 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 9951040, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                             (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                           have q75 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q72 q74
                                           have q76 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q70 q71 q75
                                           have q77 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 986814232044960, 17856⟩) (⟨0, 9951040, 17856⟩) (⟨0, 986814241996000, 17856⟩) rfl
                                           have q78 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 11160624999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩
                                             (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                           have q79 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 11160624999⟩ RankCircuits.Cash.Proof.eps)
                                             (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 986814241996000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                             (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                           have q80 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q78 q77 q79
                                           have q81 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q52 q76 q80
                                           have q82 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps))
                                           have q83 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                           let q84 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                             (RankCircuits.Cash.Proof.pre q2 20 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                           have q85 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q84 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q84 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                           let q87 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q84
                                           let q88 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q84
                                           have q89 := @RankCircuits.Cash.Proof.left1 ℝ _ q7 q87 q88 RankCircuits.Cash.Proof.z q7 q86 (@RankCircuits.Cash.Proof.azr ℝ q4 q7)
                                           have q90 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q82 q83 q21 q85 q89
                                           have q91 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q90)
                                           have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q6) (@Eq.refl Bool true)
                                           have q93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q84) (@Eq.refl Bool true)
                                           let q94 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                           have q95 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q93 (@RankCircuits.Cash.Proof.aj ℝ q4 q94 q88)
                                           let q96 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
                                           have q97 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q96
                                           let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 4 RankCircuits.Cash.Proof.eps)
                                           have q99 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q98
                                           let q100 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q96) 1 RankCircuits.Cash.Proof.eps
                                           have q101 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q100 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q100 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                           let q103 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q98) 1 RankCircuits.Cash.Proof.eps
                                           let q104 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q103
                                           have q105 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q102 (@RankCircuits.Cash.Proof.azr ℝ q4 q104)
                                           have q106 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q97 q99 q13 q101 q105
                                           have q107 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q106)
                                           have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q103) (@Eq.refl Bool true)
                                           have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q100) (@Eq.refl Bool true)
                                           let q110 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q103
                                           let q111 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q100
                                           have q112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q108 q109 (@RankCircuits.Cash.Proof.aj ℝ q4 q110 q111)
                                           have q113 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q91 q95) (RankCircuits.Cash.Proof.heqMul _ _ _ q107 q112)
                                             (@RankCircuits.Cash.Proof.both ℝ _ q94 q88 q110 q111 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q94 q110) (@RankCircuits.Cash.Proof.aj ℝ _ q88 q111) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                           have q114 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                           have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                           have q116 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                           have q117 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q115 q116
                                           have q118 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q38 q117)
                                           have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q119 q27
                                           have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q10 rfl
                                           have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q43 rfl
                                           have q123 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q121 q122 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                           have q124 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q114 q123 (RankCircuits.Cash.L.negD _ _ 1 q120 q118)
                                           have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                           have q126 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q25 q125 q27
                                           have q127 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                             ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q126 q124)
                                           have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 11160624999⟩) (⟨0, 427504694996232486039, 11160624999⟩) q10 rfl
                                           have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 11160624999⟩) (⟨986814246281680, 0, 17856⟩) q43 rfl
                                           have q130 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q128 q129 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                           have q131 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q127 q48 q130
                                           have q132 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q113 q131 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                             (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                           have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨427504694996232486039, 0, 11160624999⟩) (⟨0, 427504694996232486039, 11160624999⟩) rfl
                                           have q134 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                           have q135 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q133 q134
                                           have q136 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 986814241996000, 17856⟩) (⟨986814246281680, 0, 17856⟩) (⟨240, 0, 0⟩) rfl
                                           let q137 := RankCircuits.Cash.Proof.node q94 q110
                                           have q138 := @RankCircuits.Cash.Proof.aj ℝ q4 q137 (RankCircuits.Cash.Proof.leaf ⟨240, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                           have q139 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q136 q138
                                           let q140 := RankCircuits.Cash.Proof.node q137 (RankCircuits.Cash.Proof.leaf ⟨240, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                           have q141 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q140
                                           have q142 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q135 q139 q141
                                           have q143 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                             (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q140) (RankCircuits.Cash.Proof.node q88 q111)
                                           have q144 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q142 q143
                                           have q145 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q81 q132 q144
                                           let q146 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 5 RankCircuits.Cash.Proof.eps)
                                           have q147 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q146
                                           have q148 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 10 RankCircuits.Cash.Proof.eps))
                                           let q149 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q146) 1 RankCircuits.Cash.Proof.eps
                                           have q150 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q149 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q151 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q149 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                           let q152 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                             (RankCircuits.Cash.Proof.pre q2 10 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                           let q153 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q152
                                           have q154 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q151 (@RankCircuits.Cash.Proof.azr ℝ q4 q153)
                                           have q155 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q147 q148 q17 q150 q154
                                           have q156 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q155)
                                           have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q152) (@Eq.refl Bool true)
                                           have q158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q149) (@Eq.refl Bool true)
                                           have q159 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q152) (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q149)
                                           have q160 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q157 q158 q159
                                           have q161 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                           have q162 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q152 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q163 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q152 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q164 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q84)
                                           have q165 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q163 q164
                                           have q166 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q148 q82 q19 q162 q165
                                           have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q168 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q152) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q84) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q152)
                                             (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q84) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q163 q167 q27
                                           have q169 := RankCircuits.Cash.L.negD _ _ 4 q168 (RankCircuits.Cash.L.packD _ _ q166)
                                           have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q152) rfl
                                           have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q84) rfl
                                           let q172 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q84
                                           have q173 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@RankCircuits.Cash.Proof.aj ℝ q4 q153 q172)
                                           have q174 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q161 q173 q169
                                           have q175 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q153 q172) RankCircuits.Cash.Proof.Kind.eq q174
                                           have q176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q152) rfl
                                           have q177 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q84) rfl
                                           have q178 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q152) q87
                                           have q179 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q176 q177 q178
                                           have q180 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q156 q160) (RankCircuits.Cash.Proof.heqMul _ _ _ q175 q179) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ q87 _
                                             (@RankCircuits.Cash.Proof.right0 ℝ _ _ q87 _ _ q87 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q152 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q87))
                                             (@RankCircuits.Cash.Proof.aj ℝ _ q87 _))
                                           let q182 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
                                           let q183 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q182
                                           let q184 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q183) 1 RankCircuits.Cash.Proof.eps
                                           let q185 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q184
                                           let q186 := RankCircuits.Cash.Proof.node q104 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q149) q185)
                                           have q187 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q183
                                           have q188 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q103 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q189 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q184 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           let q190 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q149
                                           have q191 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q189 (@RankCircuits.Cash.Proof.azr ℝ q4 q190)
                                           have q192 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q188 q191 (@RankCircuits.Cash.Proof.azl ℝ q4 q190)
                                           have q193 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q99 q187 q147 q15 (@RankCircuits.Cash.Proof.aj ℝ q4 q104 q185) q192
                                           have q197 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q27
                                           have q198 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q197 (@RankCircuits.Cash.Proof.azr ℝ q4 q183)
                                           have q199 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q198 (And.left (ssmall e))
                                           have q201 := fun (q196 : RankCircuits.Cash.L.D q96 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q11 1 1 _ (RankCircuits.Cash.L.packD _ _ q199) (RankCircuits.Cash.L.packD _ _ q199) q196 rfl
                                           have q203 := fun (q195 : RankCircuits.Cash.L.D q98 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q13 _ _ _ (RankCircuits.Cash.L.refute _ _ q201) (RankCircuits.Cash.L.refute _ _ q201) q195 rfl
                                           have q205 := fun (q194 : RankCircuits.Cash.L.D q146 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ 1 _ (RankCircuits.Cash.L.refute _ _ q203) (RankCircuits.Cash.L.packD _ _ q199) q194 rfl
                                           have q206 := @RankCircuits.Cash.L.weaken ℝ _ q146 1 3 rfl (RankCircuits.Cash.L.refute _ _ q205)
                                           have q207 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q208 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q149 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q209 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q184 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q210 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q149) q185 q190 (RankCircuits.Cash.Proof.leaf
                                             ⟨0, 1, 0⟩ q184) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q208 q209 q27
                                           have q211 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q207 q210 q27
                                           have q213 := fun (q181 : RankCircuits.Cash.L.D q186 3) => RankCircuits.Cash.L.orClash _ _ _ _ q193 q206 (RankCircuits.Cash.L.negD _ _ _ q211 q181)
                                           have q214 := @RankCircuits.Cash.L.unpackD ℝ q4 q186 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q213)
                                           have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q103) rfl
                                           have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q149) rfl
                                           have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q184) rfl
                                           let q218 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q149
                                           let q219 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q184
                                           have q220 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q216 q217 (@RankCircuits.Cash.Proof.aj ℝ q4 q218 q219)
                                           let q221 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q103
                                           have q222 := @RankCircuits.Cash.Proof.aj ℝ q4 q221 (RankCircuits.Cash.Proof.node q218 q219)
                                           have q223 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q215 q220 q222
                                           have q225 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
                                           have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q10 rfl
                                           have q227 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                           have q228 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                                           have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q10 rfl
                                           have q230 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                           have q231 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q10 rfl
                                           have q232 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q233 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q38 q38 q55 q55 q231 q232
                                           have q234 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q233 q38 q228 q55 q229 q230
                                           have q235 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q234 q234 q225 q225 q226 q227
                                           have q236 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨64, 0, 0⟩) rfl
                                           have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q10 rfl
                                           have q238 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q235 q54 q236 q56 q237 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                           have q239 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
                                           have q240 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
                                           have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                           have q242 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                           have q243 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q244 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q243 q242 q27
                                           have q245 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q8 q238 q239 q240 q241 q244
                                           have q246 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                           have q247 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q183 (RankCircuits.Cash.Proof.leaf
                                             ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q183 q246 (@RankCircuits.Cash.Proof.azl ℝ q4 q183)
                                           have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q10 rfl
                                           have q249 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                           have q250 := RankCircuits.Cash.L.posScaleD _ _ _ _ q239 q248 q249
                                           have q251 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                           have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q10 rfl
                                           have q253 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000000) q252
                                           have q254 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q253 q248
                                           have q255 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 1000000) q254
                                           have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q182 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q257 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q2) q256
                                           have q258 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q182)
                                           have q259 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q255 q257 q258
                                           have q260 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q259 (And.right (ssmall e))
                                           have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q182) rfl
                                           have q262 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q241 q261 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                           have q263 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q240 q262 (RankCircuits.Cash.L.packD _ _ q260)
                                           have q264 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q182 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                           have q265 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q25 q264 q27
                                           have q266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q10 rfl
                                           have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q182) rfl
                                           have q268 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q183
                                           have q269 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q266 q267 q268
                                           have q270 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q239 q269 (RankCircuits.Cash.L.negD _ _ _ q265 q263)
                                           have q271 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                           have q272 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q273 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q272 q271 q27
                                           have q274 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q273 (@RankCircuits.Cash.Proof.azl ℝ q4 q185)
                                           have q276 := fun (q224 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                             (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩
                                             (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q185) 1) =>
                                             RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q187 q245 q247 q274 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q199) q250 q270 q224 (@Eq.refl Bool true)
                                           have q277 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q273 q209 q27
                                           have q278 := RankCircuits.Cash.L.negD _ _ _ q277 (RankCircuits.Cash.L.refute _ _ q276)
                                           have q279 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                             (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩
                                             (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf
                                             ⟨0, 1, 0⟩ q184)) RankCircuits.Cash.Proof.Kind.ge q278
                                           have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q184) rfl
                                           have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨40, 0, 0⟩) (⟨0, 240, 0⟩) q43 rfl
                                           have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) q65 rfl
                                           have q283 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                             (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                           have q284 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q282 q281 q283
                                           have q285 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                             (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre
                                             (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ q184)
                                           have q286 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q284 q280 q285
                                           have q287 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q279 q71 q286
                                           have q288 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q184 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q289 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q184 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q290 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q100)
                                           have q291 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q289 q290
                                           have q292 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q187 q97 q11 q288 q291
                                           have q293 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q294 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q184) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q100) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q184)
                                             (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q100) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q289 q293 q27
                                           have q295 := RankCircuits.Cash.L.negD _ _ 4 q294 (RankCircuits.Cash.L.packD _ _ q292)
                                           have q296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q184) rfl
                                           have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q100) rfl
                                           let q298 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q100
                                           have q299 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q296 q297 (@RankCircuits.Cash.Proof.aj ℝ q4 q185 q298)
                                           have q300 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q161 q299 q295
                                           have q301 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q185 q298) RankCircuits.Cash.Proof.Kind.eq q300
                                           have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q184) rfl
                                           have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q100) rfl
                                           let q304 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q100
                                           have q305 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q184) q304
                                           have q306 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q302 q303 q305
                                           have q307 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q184 (⟨0, 40, 0⟩) (⟨32, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                           let q308 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q184
                                           have q309 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q307 (@RankCircuits.Cash.Proof.aj ℝ q4 q308 q304)
                                           have q310 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                             (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre
                                             (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node q308 q304)
                                           have q311 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q309 q310
                                           have q312 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q287 (RankCircuits.Cash.Proof.heqMul _ _ _ q301 q306) q311
                                           have q313 := @RankCircuits.Cash.Proof.aj ℝ q4 q221 (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                           let q314 := RankCircuits.Cash.Proof.node q221 (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                           have q315 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q314
                                           have q316 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q313 q315
                                           have q317 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q184 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                           have q318 := @RankCircuits.Cash.Proof.right0 ℝ _ q308 q304 q219 RankCircuits.Cash.Proof.z q304 q317 (@RankCircuits.Cash.Proof.azl ℝ q4 q304)
                                           have q319 := @RankCircuits.Cash.Proof.left1 ℝ _ q218 q219 (RankCircuits.Cash.Proof.node q308 q304) q304 (RankCircuits.Cash.Proof.node q218 q304) q318 (@RankCircuits.Cash.Proof.aj ℝ q4 q218 q304)
                                           let q320 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q314
                                           have q321 := @RankCircuits.Cash.Proof.aj ℝ q4 q320 (RankCircuits.Cash.Proof.node q218 q304)
                                           have q322 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q316 q319 q321
                                           have q323 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q214 q223) q312 q322
                                           have q324 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q149 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                           have q325 := @RankCircuits.Cash.Proof.right0 ℝ _ q218 q304 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q149) RankCircuits.Cash.Proof.z q304 q324 (@RankCircuits.Cash.Proof.azl ℝ q4 q304)
                                           have q326 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q325 (@RankCircuits.Cash.Proof.aj ℝ q4 q87 q304)
                                           have q327 := @RankCircuits.Cash.Proof.aj ℝ q4 q320 (RankCircuits.Cash.Proof.node q87 q304)
                                           have q328 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q326 q327
                                           have q329 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q180 q323 q328
                                           have q330 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
                                           have q331 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q103 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                           have q332 := @RankCircuits.Cash.Proof.left1 ℝ _ q94 q110 q221 RankCircuits.Cash.Proof.z q94 q331 (@RankCircuits.Cash.Proof.azr ℝ q4 q94)
                                           have q333 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨240, 0, 0⟩) (⟨0, 240, 0⟩) rfl
                                           have q334 := @RankCircuits.Cash.Proof.both ℝ _ q137 (RankCircuits.Cash.Proof.leaf ⟨240, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q221 (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                             (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q94 RankCircuits.Cash.Proof.z q94 q332 q333 (@RankCircuits.Cash.Proof.azr ℝ q4 q94)
                                           have q335 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q330 q334 (@RankCircuits.Cash.Proof.azl ℝ q4 q94)
                                           have q336 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q84 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                           have q337 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q100 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                           have q338 := @RankCircuits.Cash.Proof.both ℝ _ q88 q111 q87 q304 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q336 q337 q27
                                           have q339 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                             (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q140) (RankCircuits.Cash.Proof.node q88 q111) q320
                                             (RankCircuits.Cash.Proof.node q87 q304) q94 RankCircuits.Cash.Proof.z q94 q335 q338 (@RankCircuits.Cash.Proof.azr ℝ q4 q94)
                                           have q340 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q145 q329 q339
                                           have q341 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q343 := fun (q1 : (¬0 ≤ 1 - q2 ^ 40 :)) => have q30 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q29 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                             have q33 := (RankCircuits.Cash.L.negD _ _ 1 q32 (RankCircuits.Cash.L.packD _ _ q30) :); have q35 := (fun (q3 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _
                                             (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q8 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                             (@RankCircuits.Cash.Proof.azr ℝ q4 q7) _ 1 1 _ (@RankCircuits.Cash.L.topD ℝ _ _) (RankCircuits.Cash.L.packD _ _ q9) (RankCircuits.Cash.L.negD _ _ 2 q28 q33) q3 rfl :);
                                             have q36 := (@RankCircuits.Cash.L.unpackD ℝ q4 q7 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q35) :);
                                             have q342 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 q340 q341 :); (RankCircuits.Cash.Proof.hfalse q342 :)
                                           exact Classical.byContradiction q343))).trans ?_
  have a : 3 ≤ e.s^40 * t e := by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                   let q3 := e.s
                                   let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                   have q5 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 198120⟩) rfl
                                   have q6 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                   have q7 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                   have q8 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl
                                   have q9 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                   have q10 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q10 rfl
                                   have q12 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198121, 0, 0⟩) q12 rfl
                                   have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨0, 125000, 0⟩) (⟨125000, 0, 0⟩) rfl
                                   have q15 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨198121, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q16 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q6 q7 q8 q9 q11 q13 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q14 q15) (@Eq.refl Bool true)
                                   have q17 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 198120⟩) (⟨1, 0, 0⟩) q17 rfl
                                   have q19 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 125000, 0⟩) (⟨1, 0, 198120⟩) (⟨0, 125000, 198120⟩) q19 rfl
                                   have q21 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q18 q20 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q22 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q5 q21 (RankCircuits.Cash.L.packD _ _ q16)
                                   have q23 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 125000, 198120⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                     (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q22
                                   let q25 := q3⁻¹
                                   let q26 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 3 RankCircuits.Cash.Proof.eps)
                                   let q27 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q26) 1 RankCircuits.Cash.Proof.eps
                                   let q28 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                                   let q29 := RankCircuits.Cash.Proof.pre (Real.log q25) 1 RankCircuits.Cash.Proof.eps
                                   let q30 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q29
                                   let q31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 2 RankCircuits.Cash.Proof.eps)
                                   let q32 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q31) 1 RankCircuits.Cash.Proof.eps
                                   let q33 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q28 q30) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32)
                                   have q34 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q31
                                   have q35 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q26
                                   have q36 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                   have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 2 1 q36) rfl
                                   have q38 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q25)
                                   have q39 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q25) q38
                                   let q40 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q32
                                   let q41 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                                   have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q43 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.azr ℝ q4 q28)
                                   have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q45 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q28 q30) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q32) q41 q40 q28 RankCircuits.Cash.Proof.z q28 q43 q44
                                     (@RankCircuits.Cash.Proof.azr ℝ q4 q28)
                                   have q46 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q34 q39 q35 q37 (@RankCircuits.Cash.Proof.ajs ℝ q4 q40 q41) q45
                                   have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 1 1 q36) rfl
                                   have q51 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 q3)
                                   let q57 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                   have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q59 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q58
                                   have q60 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
                                   have q61 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q59 q60
                                   have q63 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3)
                                     (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
                                   have q64 := RankCircuits.Cash.L.negD _ _ 1 q58 (RankCircuits.Cash.L.packD _ _ q63)
                                   have q66 := fun (q56 : q3 ≤ 0) => have q62 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q61 q56 :); have q65 := (RankCircuits.Cash.L.intersect _ 5 2
                                     (RankCircuits.Cash.L.packD _ _ q62) q64 :); (RankCircuits.Cash.L.botD _ q65 :)
                                   have q67 := fun (q50 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 1 RankCircuits.Cash.Proof.eps)) 6) => have q55 := (fun (q52 : 0 < q3⁻¹) =>
                                     have q53 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q3 q3 _ _
                                     (@RankCircuits.Cash.Proof.normAtom ℝ _ q3) (@RankCircuits.Cash.Proof.normAtom ℝ _ q3) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q25)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                                     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q52 :); have q54 := (RankCircuits.Cash.L.intersect _ 1 _
                                     (RankCircuits.Cash.L.packD _ _ q53) q50 :); (RankCircuits.Cash.L.botD _ q54 :) :); (Or.elim (And.left (And.right q51)) q55 q66 :)
                                   have q69 := fun (q48 : RankCircuits.Cash.L.D q31 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _ (RankCircuits.Cash.L.refute _ _ q67) (RankCircuits.Cash.L.refute _ _ q67) q48 rfl
                                   have q71 := fun (q47 : RankCircuits.Cash.L.D q26 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q37 _ _ _ (RankCircuits.Cash.L.refute _ _ q69) (RankCircuits.Cash.L.refute _ _ q67) q47 rfl
                                   have q72 := @RankCircuits.Cash.L.weaken ℝ _ q26 1 3 rfl (RankCircuits.Cash.L.refute _ _ q71)
                                   have q73 := fun (q24 : RankCircuits.Cash.L.D q33 3) => RankCircuits.Cash.L.orClash _ _ _ _ q46 q72 q24
                                   have q74 := @RankCircuits.Cash.L.unpackD ℝ q4 q33 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q73)
                                   have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4000000, 0, 198120⟩) (⟨0, 4000000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q32) rfl
                                   have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4000000, 0, 198120⟩) (⟨4000000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q27) (@Eq.refl Bool true)
                                   have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4000000, 0, 198120⟩) (⟨0, 4000000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q29) rfl
                                   let q78 := RankCircuits.Cash.Proof.leaf ⟨4000000, 0, 198120⟩ q27
                                   let q79 := RankCircuits.Cash.Proof.leaf ⟨0, 4000000, 198120⟩ q29
                                   have q80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q76 q77 (@RankCircuits.Cash.Proof.aj ℝ q4 q78 q79)
                                   let q81 := RankCircuits.Cash.Proof.leaf ⟨0, 4000000, 198120⟩ q32
                                   have q82 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q78 q79) q81
                                   have q83 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q80 q75 q82
                                   have q84 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q3))
                                   have q85 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q86 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Real.log q3)
                                   let q87 := RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps
                                   have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   let q89 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q87
                                   have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q86 q88) (RankCircuits.Cash.Proof.normNeg _ _ _ q38 q85) (@RankCircuits.Cash.Proof.ajs ℝ q4 q89 q30)
                                   have q91 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q90 q84
                                   have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q93 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                   have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q42 q92 q93
                                   have q95 := RankCircuits.Cash.L.negD _ _ 4 q94 (RankCircuits.Cash.L.packD _ _ q91)
                                   let q96 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q87
                                   have q97 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q41 q96) RankCircuits.Cash.Proof.Kind.eq q95
                                   have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12500000, 0, 198120⟩) (⟨12500000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q29) rfl
                                   have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12500000, 0, 198120⟩) (⟨12500000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q87) rfl
                                   have q100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q98 q99 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 50 50 q36) rfl
                                   let q102 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 50 RankCircuits.Cash.Proof.eps)
                                   have q103 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q102
                                   let q104 := RankCircuits.Cash.Proof.pre q25 100 RankCircuits.Cash.Proof.eps
                                   let q105 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q104
                                   have q106 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q105
                                   let q107 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q102) 1 RankCircuits.Cash.Proof.eps
                                   have q108 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q107 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q107 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   let q110 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q105) 1 RankCircuits.Cash.Proof.eps
                                   let q111 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q110
                                   have q112 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q109 (@RankCircuits.Cash.Proof.azr ℝ q4 q111)
                                   have q113 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q103 q106 q101 q108 q112
                                   have q114 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q113)
                                   have q115 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q110) (@Eq.refl Bool true)
                                   have q116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 250000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q107) (@Eq.refl Bool true)
                                   let q117 := RankCircuits.Cash.Proof.leaf ⟨125000, 0, 198120⟩ q110
                                   have q118 := @RankCircuits.Cash.Proof.aj ℝ q4 q117 (RankCircuits.Cash.Proof.leaf ⟨0, 250000, 198120⟩ q107)
                                   have q119 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q115 q116 q118
                                   have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 25 25 q36) rfl
                                   let q121 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 25 RankCircuits.Cash.Proof.eps)
                                   have q122 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q121
                                   let q123 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q121) 1 RankCircuits.Cash.Proof.eps
                                   have q124 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q123 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q123 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q126 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q107)
                                   have q127 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q125 q126
                                   have q128 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q122 q103 q120 q124 q127
                                   have q129 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q128)
                                   have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨250000, 0, 198120⟩) (⟨250000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q107) rfl
                                   have q131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨250000, 0, 198120⟩) (⟨0, 500000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q123) (@Eq.refl Bool true)
                                   let q132 := RankCircuits.Cash.Proof.leaf ⟨0, 500000, 198120⟩ q123
                                   have q133 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨250000, 0, 198120⟩ q107) q132
                                   have q134 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q130 q131 q133
                                   have q135 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q114 q119) (RankCircuits.Cash.Proof.heqMul _ _ _ q129 q134) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q132 _ q117 _
                                     (@RankCircuits.Cash.Proof.left1 ℝ _ q117 _ _ _ q117 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q107 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q117))
                                     (@RankCircuits.Cash.Proof.aj ℝ _ q117 q132))
                                   have q136 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q97 q100) q135 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                     (@RankCircuits.Cash.Proof.right0 ℝ _ q117 q132 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q117) (@RankCircuits.Cash.Proof.aj ℝ _ _ q132)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                   have q137 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q29 (⟨0, 4000000, 198120⟩) (⟨12500000, 0, 198120⟩) (⟨8500000, 0, 198120⟩) rfl
                                   let q138 := RankCircuits.Cash.Proof.leaf ⟨8500000, 0, 198120⟩ q29
                                   have q139 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q137 (@RankCircuits.Cash.Proof.aj ℝ q4 q138 q117)
                                   let q140 := RankCircuits.Cash.Proof.node q138 q117
                                   have q141 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q139 (@RankCircuits.Cash.Proof.aj ℝ q4 q78 q140)
                                   let q142 := RankCircuits.Cash.Proof.node q78 q140
                                   let q143 := RankCircuits.Cash.Proof.node q132 q81
                                   have q144 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q141 (@RankCircuits.Cash.Proof.ajs ℝ q4 q81 q132) (@RankCircuits.Cash.Proof.aj ℝ q4 q142 q143)
                                   have q145 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q142 q143) (RankCircuits.Cash.Proof.leaf ⟨12500000, 0, 198120⟩ q87)
                                   have q146 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q144 q145
                                   have q147 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q74 q83) q136 q146
                                   let q149 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 5 RankCircuits.Cash.Proof.eps)
                                   let q150 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q149) 1 RankCircuits.Cash.Proof.eps
                                   let q151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q150
                                   let q152 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 4 RankCircuits.Cash.Proof.eps)
                                   let q153 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q152) 1 RankCircuits.Cash.Proof.eps
                                   let q154 := RankCircuits.Cash.Proof.node q151 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q153) q89)
                                   have q155 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q152
                                   have q156 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q149
                                   have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q36) rfl
                                   have q158 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q86
                                   let q159 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q153
                                   have q160 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q153 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q161 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q160 q92 q93
                                   have q162 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q161 (@RankCircuits.Cash.Proof.azr ℝ q4 q151)
                                   have q163 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q155 q158 q156 q157 (@RankCircuits.Cash.Proof.aj ℝ q4 q159 q96) q162
                                   have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q36) rfl
                                   let q168 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)
                                   have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q36) rfl
                                   have q171 := fun (q167 : RankCircuits.Cash.L.D q168 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q169 1 1 _ (RankCircuits.Cash.L.packD _ _ q63) (RankCircuits.Cash.L.packD _ _ q63) q167 rfl
                                   have q173 := fun (q165 : RankCircuits.Cash.L.D q152 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q166 _ _ _ (RankCircuits.Cash.L.refute _ _ q171) (RankCircuits.Cash.L.refute _ _ q171) q165 rfl
                                   have q175 := fun (q164 : RankCircuits.Cash.L.D q149 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q157 _ 1 _ (RankCircuits.Cash.L.refute _ _ q173) (RankCircuits.Cash.L.packD _ _ q63) q164 rfl
                                   have q176 := @RankCircuits.Cash.L.weaken ℝ _ q149 1 3 rfl (RankCircuits.Cash.L.refute _ _ q175)
                                   have q178 := fun (q148 : RankCircuits.Cash.L.D q154 3) => RankCircuits.Cash.L.orClash _ _ _ _ q163 q176 q148
                                   have q179 := @RankCircuits.Cash.L.unpackD ℝ q4 q154 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q178)
                                   have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 198120⟩) (⟨1000000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q150) (@Eq.refl Bool true)
                                   have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 198120⟩) (⟨0, 1000000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q153) rfl
                                   have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 198120⟩) (⟨0, 1000000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q87) rfl
                                   have q183 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q181 q182 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   let q184 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 198120⟩ q150
                                   let q185 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 198120⟩ q153
                                   let q186 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 198120⟩ q87
                                   have q187 := @RankCircuits.Cash.Proof.aj ℝ q4 q184 (RankCircuits.Cash.Proof.node q185 q186)
                                   have q188 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q180 q183 q187
                                   let q190 := RankCircuits.Cash.Proof.pre q3 40 q104
                                   let q191 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q190
                                   let q192 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q191) 1 RankCircuits.Cash.Proof.eps
                                   let q193 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q192
                                   have q194 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q191
                                   have q195 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                   have q196 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q195 (@RankCircuits.Cash.Proof.azl ℝ q4 q191)
                                   have q198 := RankCircuits.Cash.Proof.preL q3 _ _ _ 40 (@RankCircuits.Cash.Proof.epsL ℝ q4 q104)
                                   have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q198 rfl
                                   let q201 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 40 RankCircuits.Cash.Proof.eps)
                                   have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 20 20 q36) rfl
                                   let q204 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 20 RankCircuits.Cash.Proof.eps)
                                   have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 10 10 q36) rfl
                                   let q207 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 10 RankCircuits.Cash.Proof.eps)
                                   have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5 5 q36) rfl
                                   have q210 := fun (q206 : RankCircuits.Cash.L.D q207 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q208 _ _ _ (RankCircuits.Cash.L.refute _ _ q175) (RankCircuits.Cash.L.refute _ _ q175) q206 rfl
                                   have q212 := fun (q203 : RankCircuits.Cash.L.D q204 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q205 _ _ _ (RankCircuits.Cash.L.refute _ _ q210) (RankCircuits.Cash.L.refute _ _ q210) q203 rfl
                                   have q214 := fun (q200 : RankCircuits.Cash.L.D q201 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q202 _ _ _ (RankCircuits.Cash.L.refute _ _ q212) (RankCircuits.Cash.L.refute _ _ q212) q200 rfl
                                   have q218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 24 1 q36) rfl
                                   let q220 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 24 RankCircuits.Cash.Proof.eps)
                                   have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 12 12 q36) rfl
                                   let q223 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 12 RankCircuits.Cash.Proof.eps)
                                   have q224 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 6 6 q36) rfl
                                   let q226 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q25 6 RankCircuits.Cash.Proof.eps)
                                   have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q25 _ _ _ 3 3 q36) rfl
                                   have q229 := fun (q225 : RankCircuits.Cash.L.D q226 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q227 _ _ _ (RankCircuits.Cash.L.refute _ _ q71) (RankCircuits.Cash.L.refute _ _ q71) q225 rfl
                                   have q231 := fun (q222 : RankCircuits.Cash.L.D q223 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q224 _ _ _ (RankCircuits.Cash.L.refute _ _ q229) (RankCircuits.Cash.L.refute _ _ q229) q222 rfl
                                   have q233 := fun (q219 : RankCircuits.Cash.L.D q220 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q221 _ _ _ (RankCircuits.Cash.L.refute _ _ q231) (RankCircuits.Cash.L.refute _ _ q231) q219 rfl
                                   have q235 := fun (q217 : RankCircuits.Cash.L.D q121 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q218 _ _ _ (RankCircuits.Cash.L.refute _ _ q233) (RankCircuits.Cash.L.refute _ _ q67) q217 rfl
                                   have q237 := fun (q216 : RankCircuits.Cash.L.D q102 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q120 _ _ _ (RankCircuits.Cash.L.refute _ _ q235) (RankCircuits.Cash.L.refute _ _ q235) q216 rfl
                                   have q239 := fun (q215 : RankCircuits.Cash.L.D q105 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q101 _ _ _ (RankCircuits.Cash.L.refute _ _ q237) (RankCircuits.Cash.L.refute _ _ q237) q215 rfl
                                   have q241 := fun (q197 : RankCircuits.Cash.L.D q191 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q199 _ _ _ (RankCircuits.Cash.L.refute _ _ q214) (RankCircuits.Cash.L.refute _ _ q239) q197
                                     (@Eq.refl Bool true)
                                   have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q36 rfl
                                   have q243 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                   have q244 := RankCircuits.Cash.L.posScaleD _ _ _ _ q8 q242 q243
                                   have q245 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 2⟩) rfl
                                   have q246 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ q168 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _
                                     (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3)) q169) q166
                                   have q247 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q246 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q3) q157
                                   have q248 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q247 q208
                                   have q249 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q248 q205
                                   have q250 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q249 q202
                                   have q251 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q25 2 q31 _ q26 (@RankCircuits.Cash.Proof.powDouble ℝ _ q25 1 _ q31
                                     (@RankCircuits.Cash.Proof.normPowOne ℝ _ q25 _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q25)) q49) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q25) q37) q227
                                   have q252 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q251 q224
                                   have q253 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q252 q221
                                   have q254 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q253 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q25) q218
                                   have q255 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q254 q120
                                   have q256 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q255 q101
                                   have q257 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q250 q256 q199
                                   have q258 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q190 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q259 := @RankCircuits.Cash.Proof.normNeg ℝ _ (q3 ^ 40 * q25 ^ 100 :) q191 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q190) q257 q258
                                   have q260 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 3) q259 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) q36 rfl
                                   have q263 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q190) (@Eq.refl Bool true)
                                   have q264 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ q190)
                                   have q265 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q262 q263 q264
                                   have q267 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q268 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q190 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                   have q269 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ q190) (RankCircuits.Cash.Proof.leaf
                                     ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ q190) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q267 q268 q93
                                   have q270 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q36 rfl
                                   have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q190) rfl
                                   have q272 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ RankCircuits.Cash.Proof.eps) q191
                                   have q273 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ q190) (RankCircuits.Cash.Proof.leaf
                                     ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ RankCircuits.Cash.Proof.eps) q191 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                     ⟨0, 3, 0⟩ RankCircuits.Cash.Proof.eps) q191) q270 q271 q272
                                   have q275 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q276 := @RankCircuits.Cash.Proof.left1 ℝ _ q193 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q193 q275 (@RankCircuits.Cash.Proof.azr ℝ q4 q193)
                                   have q279 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q192 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q280 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q279 q275 q93
                                   let q282 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q192
                                   have q284 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨125000, 0, 198120⟩) rfl
                                   have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q192) rfl
                                   have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125000, 0, 198120⟩) (⟨125000, 0, 198120⟩) q19 rfl
                                   have q287 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q285 q286 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   let q290 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q201) 1 RankCircuits.Cash.Proof.eps
                                   let q291 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q290
                                   let q292 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q111 q282) q291
                                   have q293 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q201
                                   have q294 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q290 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q295 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q296 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q110) q193 q111 RankCircuits.Cash.Proof.z q193 q295 (@RankCircuits.Cash.Proof.azl ℝ q4 q193)
                                   have q297 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q296 q294 (@RankCircuits.Cash.Proof.azr ℝ q4 q193)
                                   have q298 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q293 q106 q194 q199 (@RankCircuits.Cash.Proof.ajs ℝ q4 q291 q111) q297
                                   have q299 := @RankCircuits.Cash.L.weaken ℝ _ q191 1 3 rfl (RankCircuits.Cash.L.refute _ _ q241)
                                   have q300 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q290 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q301 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q302 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q192 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q303 := @RankCircuits.Cash.Proof.both ℝ _ q111 q282 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q110) q193 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q301 q302 q93
                                   have q304 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q303 q300 q93
                                   have q306 := fun (q289 : RankCircuits.Cash.L.D q292 3) => RankCircuits.Cash.L.orClash _ _ _ _ q298 q299 (RankCircuits.Cash.L.negD _ _ _ q304 q289)
                                   have q307 := @RankCircuits.Cash.L.unpackD ℝ q4 q292 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q306)
                                   have q308 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125000, 198120⟩) (⟨0, 125000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q290) rfl
                                   have q309 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125000, 198120⟩) (⟨0, 125000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q110) rfl
                                   have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q192) rfl
                                   let q311 := RankCircuits.Cash.Proof.leaf ⟨0, 125000, 198120⟩ q110
                                   let q312 := RankCircuits.Cash.Proof.leaf ⟨125000, 0, 198120⟩ q192
                                   have q313 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q309 q310 (@RankCircuits.Cash.Proof.aj ℝ q4 q311 q312)
                                   let q314 := RankCircuits.Cash.Proof.leaf ⟨0, 125000, 198120⟩ q290
                                   have q315 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q311 q312) q314
                                   have q316 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q313 q308 q315
                                   have q318 := @RankCircuits.Cash.Proof.aj ℝ q4 q186 (RankCircuits.Cash.Proof.leaf ⟨125000, 0, 198120⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   let q319 := RankCircuits.Cash.Proof.node q186 (RankCircuits.Cash.Proof.leaf ⟨125000, 0, 198120⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q320 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q318 (@RankCircuits.Cash.Proof.aj ℝ q4 q319 q314)
                                   let q321 := RankCircuits.Cash.Proof.node q319 q314
                                   have q322 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q320 (@RankCircuits.Cash.Proof.aj ℝ q4 q185 q321)
                                   have q323 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q311 q184) (RankCircuits.Cash.Proof.node q185 q321)
                                   have q324 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q184 q311) q322 q323
                                   have q326 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl
                                   have q327 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q226
                                   have q328 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q27 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q329 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q27 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   let q330 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q226) 1 RankCircuits.Cash.Proof.eps
                                   let q331 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q330
                                   have q332 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q329 (@RankCircuits.Cash.Proof.azl ℝ q4 q331)
                                   have q333 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q35 q327 q227 q328 q332
                                   have q334 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q330 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q335 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q329 q334 q93
                                   have q336 := RankCircuits.Cash.L.negD _ _ 4 q335 (RankCircuits.Cash.L.packD _ _ q333)
                                   have q337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q27) rfl
                                   have q338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q330) rfl
                                   let q339 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q330
                                   have q340 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q337 q338 (@RankCircuits.Cash.Proof.aj ℝ q4 q28 q339)
                                   have q341 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q326 q340 q336
                                   have q342 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q28 q339) RankCircuits.Cash.Proof.Kind.eq q341
                                   have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4000000, 198120⟩) (⟨0, 4000000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q27) rfl
                                   have q344 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4000000, 198120⟩) (⟨2000000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q330) rfl
                                   let q345 := RankCircuits.Cash.Proof.leaf ⟨0, 4000000, 198120⟩ q27
                                   let q346 := RankCircuits.Cash.Proof.leaf ⟨2000000, 0, 198120⟩ q330
                                   have q347 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q343 q344 (@RankCircuits.Cash.Proof.aj ℝ q4 q345 q346)
                                   let q349 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q220) 1 RankCircuits.Cash.Proof.eps
                                   let q350 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q349
                                   let q351 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q41 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q123)) q350
                                   have q352 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q220
                                   have q353 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q349 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   let q354 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q123
                                   have q355 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.azl ℝ q4 q354)
                                   have q356 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q355 q353 (@RankCircuits.Cash.Proof.azr ℝ q4 q354)
                                   have q357 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q352 q39 q122 q218 (@RankCircuits.Cash.Proof.ajs ℝ q4 q350 q41) q356
                                   have q358 := @RankCircuits.Cash.L.weaken ℝ _ q121 1 3 rfl (RankCircuits.Cash.L.refute _ _ q235)
                                   have q359 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q349 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q360 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q123 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q361 := @RankCircuits.Cash.Proof.both ℝ _ q41 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q123) q30 q354 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q85 q360 q93
                                   have q362 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q361 q359 q93
                                   have q364 := fun (q348 : RankCircuits.Cash.L.D q351 3) => RankCircuits.Cash.L.orClash _ _ _ _ q357 q358 (RankCircuits.Cash.L.negD _ _ _ q362 q348)
                                   have q365 := @RankCircuits.Cash.L.unpackD ℝ q4 q351 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q364)
                                   have q366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 500000, 198120⟩) (⟨0, 500000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q349) rfl
                                   have q367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 500000, 198120⟩) (⟨0, 500000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q29) rfl
                                   have q368 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 500000, 198120⟩) (⟨500000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q123) rfl
                                   let q369 := RankCircuits.Cash.Proof.leaf ⟨0, 500000, 198120⟩ q29
                                   let q370 := RankCircuits.Cash.Proof.leaf ⟨500000, 0, 198120⟩ q123
                                   have q371 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q367 q368 (@RankCircuits.Cash.Proof.aj ℝ q4 q369 q370)
                                   let q372 := RankCircuits.Cash.Proof.leaf ⟨0, 500000, 198120⟩ q349
                                   have q373 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q369 q370) q372
                                   have q374 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q371 q366 q373
                                   have q375 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q29 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q376 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q29 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q377 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q29) q40 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q29) RankCircuits.Cash.Proof.z q40 q376
                                     (@RankCircuits.Cash.Proof.azl ℝ q4 q40)
                                   have q378 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q39 q34 q49 q375 q377
                                   have q379 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q380 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q376 q379 q93
                                   have q381 := RankCircuits.Cash.L.negD _ _ 4 q380 (RankCircuits.Cash.L.packD _ _ q378)
                                   have q382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q29) rfl
                                   have q383 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q32) rfl
                                   have q384 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q382 q383 (@RankCircuits.Cash.Proof.aj ℝ _ q41 _)
                                   have q385 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q326 q384 q381
                                   have q386 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q41 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q32)) RankCircuits.Cash.Proof.Kind.eq q385
                                   have q387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8000000, 198120⟩) (⟨0, 8000000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q29) rfl
                                   have q388 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8000000, 198120⟩) (⟨4000000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q32) rfl
                                   have q389 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q387 q388 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q390 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q29 (⟨0, 500000, 198120⟩) (⟨0, 8000000, 198120⟩) (⟨0, 8500000, 198120⟩) rfl
                                   let q391 := RankCircuits.Cash.Proof.leaf ⟨4000000, 0, 198120⟩ q32
                                   let q392 := RankCircuits.Cash.Proof.leaf ⟨0, 8500000, 198120⟩ q29
                                   let q393 := RankCircuits.Cash.Proof.node q370 q391
                                   have q394 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q390 (@RankCircuits.Cash.Proof.aj ℝ q4 q370 q391) (@RankCircuits.Cash.Proof.aj ℝ q4 q392 q393)
                                   have q395 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q392 q393) q372
                                   have q396 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q394 q395
                                   have q397 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q365 q374) (RankCircuits.Cash.Proof.heqMul _ _ _ q386 q389) q396
                                   have q398 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q207
                                   have q399 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q204
                                   let q400 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q207) 1 RankCircuits.Cash.Proof.eps
                                   have q401 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q400 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q402 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q400 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   let q403 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q204) 1 RankCircuits.Cash.Proof.eps
                                   let q404 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q403
                                   have q405 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q402 (@RankCircuits.Cash.Proof.azr ℝ q4 q404)
                                   have q406 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q398 q399 q205 q401 q405
                                   have q407 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q406)
                                   have q408 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨250000, 0, 198120⟩) (⟨250000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q403) (@Eq.refl Bool true)
                                   have q409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨250000, 0, 198120⟩) (⟨0, 500000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q400) (@Eq.refl Bool true)
                                   let q410 := RankCircuits.Cash.Proof.leaf ⟨250000, 0, 198120⟩ q403
                                   let q411 := RankCircuits.Cash.Proof.leaf ⟨0, 500000, 198120⟩ q400
                                   have q412 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q408 q409 (@RankCircuits.Cash.Proof.aj ℝ q4 q410 q411)
                                   have q413 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q397 (RankCircuits.Cash.Proof.heqMul _ _ _ q407 q412) (@RankCircuits.Cash.Proof.both ℝ _ _ q372 q410 q411 _ _ _
                                     (@RankCircuits.Cash.Proof.left1 ℝ _ q392 q393 q410 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q393 q410) (@RankCircuits.Cash.Proof.aj ℝ _ q392 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q372 q411)
                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                   have q414 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q342 q347) q413 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _
                                     (@RankCircuits.Cash.Proof.both ℝ _ q345 q346 q392 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q345 q392) (@RankCircuits.Cash.Proof.aj ℝ _ q346 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                   let q415 := RankCircuits.Cash.Proof.node q392 q311
                                   have q416 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q311 q392) (@RankCircuits.Cash.Proof.aj ℝ q4 q345 q415)
                                   let q417 := RankCircuits.Cash.Proof.node q346 (RankCircuits.Cash.Proof.node q393 q410)
                                   let q418 := RankCircuits.Cash.Proof.node q345 q415
                                   let q419 := RankCircuits.Cash.Proof.node q184 q417
                                   have q420 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q416 (@RankCircuits.Cash.Proof.aj ℝ q4 q184 q417) (@RankCircuits.Cash.Proof.aj ℝ q4 q418 q419)
                                   let q421 := RankCircuits.Cash.Proof.node q411 q185
                                   let q422 := RankCircuits.Cash.Proof.node q372 q321
                                   have q423 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q185 q411) (@RankCircuits.Cash.Proof.ajs ℝ q4 q321 q372) (@RankCircuits.Cash.Proof.aj ℝ q4 q421 q422)
                                   have q424 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q418 q419) (RankCircuits.Cash.Proof.node q421 q422)
                                   have q425 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q420 q423 q424
                                   have q427 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q27 (⟨4000000, 0, 198120⟩) (⟨0, 4000000, 198120⟩) rfl
                                   have q428 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q29 (⟨8500000, 0, 198120⟩) (⟨0, 8500000, 198120⟩) rfl
                                   have q429 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q110 (⟨125000, 0, 198120⟩) (⟨0, 125000, 198120⟩) rfl
                                   have q430 := @RankCircuits.Cash.Proof.both ℝ _ q138 q117 q392 q311 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q428 q429 q93
                                   have q431 := @RankCircuits.Cash.Proof.both ℝ _ q78 q140 q345 q415 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q427 q430 q93
                                   have q432 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q123 (⟨0, 500000, 198120⟩) (⟨500000, 0, 198120⟩) rfl
                                   have q433 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q32 (⟨0, 4000000, 198120⟩) (⟨4000000, 0, 198120⟩) rfl
                                   have q434 := @RankCircuits.Cash.Proof.both ℝ _ q132 q81 q370 q391 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q432 q433 q93
                                   have q435 := @RankCircuits.Cash.Proof.right0 ℝ _ q393 q410 q143 RankCircuits.Cash.Proof.z q410 q434 (@RankCircuits.Cash.Proof.azl ℝ q4 q410)
                                   let q436 := RankCircuits.Cash.Proof.node q346 q410
                                   have q437 := @RankCircuits.Cash.Proof.right1 ℝ _ q346 (RankCircuits.Cash.Proof.node q393 q410) q143 q410 q436 q435 (@RankCircuits.Cash.Proof.aj ℝ q4 q346 q410)
                                   have q438 := @RankCircuits.Cash.Proof.right1 ℝ _ q184 q417 q143 q436 (RankCircuits.Cash.Proof.node q184 q436) q437 (@RankCircuits.Cash.Proof.aj ℝ q4 q184 q436)
                                   have q439 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.node q184 q436)
                                   have q440 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q431 q438 q439
                                   have q441 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q87 (⟨12500000, 0, 198120⟩) (⟨0, 1000000, 198120⟩) (⟨11500000, 0, 198120⟩) rfl
                                   let q442 := RankCircuits.Cash.Proof.leaf ⟨11500000, 0, 198120⟩ q87
                                   have q443 := @RankCircuits.Cash.Proof.aj ℝ q4 q442 (RankCircuits.Cash.Proof.leaf ⟨125000, 0, 198120⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q444 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q441 q443
                                   let q445 := RankCircuits.Cash.Proof.node q442 (RankCircuits.Cash.Proof.leaf ⟨125000, 0, 198120⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q446 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q444 (@RankCircuits.Cash.Proof.aj ℝ q4 q445 q314)
                                   let q447 := RankCircuits.Cash.Proof.node q445 q314
                                   have q448 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q446 (@RankCircuits.Cash.Proof.aj ℝ q4 q372 q447)
                                   have q449 := @RankCircuits.Cash.Proof.aj ℝ q4 q421 (RankCircuits.Cash.Proof.node q372 q447)
                                   have q450 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q448 q449
                                   have q451 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q440 q450 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q453 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q150 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q454 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q150 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q455 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q400)
                                   have q456 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q454 q455
                                   have q457 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q156 q398 q208 q453 q456
                                   have q458 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q400 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q459 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q150) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q400) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q150)
                                     (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q400) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q454 q458 q93
                                   have q460 := RankCircuits.Cash.L.negD _ _ 4 q459 (RankCircuits.Cash.L.packD _ _ q457)
                                   have q461 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q150) rfl
                                   have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q400) rfl
                                   let q463 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q400
                                   have q464 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q461 q462 (@RankCircuits.Cash.Proof.aj ℝ q4 q151 q463)
                                   have q465 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q326 q464 q460
                                   have q466 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q151 q463) RankCircuits.Cash.Proof.Kind.eq q465
                                   have q467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 198120⟩) (⟨0, 1000000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q150) rfl
                                   have q468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1000000, 198120⟩) (⟨500000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q400) rfl
                                   let q469 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 198120⟩ q150
                                   let q470 := RankCircuits.Cash.Proof.leaf ⟨500000, 0, 198120⟩ q400
                                   have q471 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q467 q468 (@RankCircuits.Cash.Proof.aj ℝ q4 q469 q470)
                                   have q472 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q168
                                   have q473 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q87 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q474 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q87 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   let q475 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q168) 1 RankCircuits.Cash.Proof.eps
                                   let q476 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q475
                                   have q477 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q474 (@RankCircuits.Cash.Proof.azr ℝ q4 q476)
                                   have q478 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q158 q472 q169 q473 q477
                                   have q479 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q478)
                                   have q480 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000000, 0, 198120⟩) (⟨2000000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q475) (@Eq.refl Bool true)
                                   have q481 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2000000, 0, 198120⟩) (⟨0, 4000000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q87) rfl
                                   have q482 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨2000000, 0, 198120⟩ q475) (RankCircuits.Cash.Proof.leaf ⟨0, 4000000, 198120⟩ q87)
                                   have q483 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q480 q481 q482
                                   have q484 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q475 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q485 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q475 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q486 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q475) q159 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q475) RankCircuits.Cash.Proof.z q159 q485
                                     (@RankCircuits.Cash.Proof.azl ℝ q4 q159)
                                   have q487 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q472 q155 q166 q484 q486
                                   have q488 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q153 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q489 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q485 q488 q93
                                   have q490 := RankCircuits.Cash.L.negD _ _ 4 q489 (RankCircuits.Cash.L.packD _ _ q487)
                                   have q491 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q475) rfl
                                   have q492 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q153) rfl
                                   let q493 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q153
                                   have q494 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q491 q492 (@RankCircuits.Cash.Proof.aj ℝ q4 q476 q493)
                                   have q495 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q326 q494 q490
                                   have q496 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q476 q493) RankCircuits.Cash.Proof.Kind.eq q495
                                   have q497 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2000000, 198120⟩) (⟨0, 2000000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q475) rfl
                                   have q498 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2000000, 198120⟩) (⟨1000000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q153) rfl
                                   let q499 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 198120⟩ q153
                                   have q500 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2000000, 198120⟩ q475) q499
                                   have q501 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q497 q498 q500
                                   have q502 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q479 q483) (RankCircuits.Cash.Proof.heqMul _ _ _ q496 q501) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ q499 _
                                     (@RankCircuits.Cash.Proof.right0 ℝ _ _ q499 _ _ q499 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q475 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q499)) (@RankCircuits.Cash.Proof.aj ℝ _ q499 _))
                                   have q503 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q466 q471) q502 (@RankCircuits.Cash.Proof.left1 ℝ _ q469 q470 _ _ _
                                     (@RankCircuits.Cash.Proof.right0 ℝ _ q499 _ q470 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q470 q499) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q469 _))
                                   have q504 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q223
                                   have q505 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q330 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q506 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q330 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   let q507 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q223) 1 RankCircuits.Cash.Proof.eps
                                   let q508 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q507
                                   have q509 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q506 (@RankCircuits.Cash.Proof.azl ℝ q4 q508)
                                   have q510 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q327 q504 q224 q505 q509
                                   have q511 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q507 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q512 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q506 q511 q93
                                   have q513 := RankCircuits.Cash.L.negD _ _ 4 q512 (RankCircuits.Cash.L.packD _ _ q510)
                                   have q514 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q330) rfl
                                   have q515 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q507) rfl
                                   have q516 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q514 q515 (@RankCircuits.Cash.Proof.aj ℝ _ q331 _)
                                   have q517 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q326 q516 q513
                                   have q518 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q331 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q507)) RankCircuits.Cash.Proof.Kind.eq q517
                                   have q519 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2000000, 198120⟩) (⟨0, 2000000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q330) rfl
                                   have q520 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2000000, 198120⟩) (⟨1000000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q507) rfl
                                   have q521 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q519 q520 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q522 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q507 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q523 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q507 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q524 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q507) q350 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q507) RankCircuits.Cash.Proof.z q350 q523
                                     (@RankCircuits.Cash.Proof.azl ℝ q4 q350)
                                   have q525 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q504 q352 q221 q522 q524
                                   have q526 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q523 q359 q93
                                   have q527 := RankCircuits.Cash.L.negD _ _ 4 q526 (RankCircuits.Cash.L.packD _ _ q525)
                                   have q528 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q507) rfl
                                   have q529 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q349) rfl
                                   have q530 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q528 q529 (@RankCircuits.Cash.Proof.aj ℝ _ q508 _)
                                   have q531 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q326 q530 q527
                                   have q532 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q508 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q349)) RankCircuits.Cash.Proof.Kind.eq q531
                                   have q533 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 198120⟩) (⟨0, 1000000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q507) rfl
                                   have q534 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1000000, 198120⟩) (⟨500000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q349) rfl
                                   have q535 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q533 q534 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q536 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q518 q521) (RankCircuits.Cash.Proof.heqMul _ _ _ q532 q535) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                     (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q507 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                   have q537 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 248775⟩) rfl
                                   have q538 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                   have q539 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15625, 0, 0⟩) rfl
                                   have q540 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q12 rfl
                                   have q541 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   have q542 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q541 (@Eq.refl Bool true)
                                   have q543 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                   have q544 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q545 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q543 q544
                                   have q546 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q7 q538 q9 q539 q540 q542 q545 (@Eq.refl Bool true)
                                   have q547 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨17857, 0, 0⟩) (⟨0, 17857, 0⟩) rfl
                                   have q548 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q543 q547 q93
                                   have q549 := RankCircuits.Cash.L.negD _ _ 1 q548 (RankCircuits.Cash.L.packD _ _ q546)
                                   have q550 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q17 rfl
                                   have q551 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   have q552 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) q551 (@Eq.refl Bool true)
                                   have q553 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q554 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q550 q552 q553
                                   have q555 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q537 q554 q549
                                   have q556 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q557 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 17857, 248775⟩) (⟨17857, 0, 248775⟩) rfl
                                   have q558 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q556 q557 q93
                                   have q559 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 248775⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q558 q555)
                                   have q560 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨169620000000, 0, 321622426⟩) rfl
                                   have q561 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨169620000000, 0, 321622426⟩) (⟨0, 169620000000, 321622426⟩) q17 rfl
                                   have q562 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨169620000000, 0, 321622426⟩) (⟨7500000, 0, 198120⟩) q551 rfl
                                   have q563 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 169620000000, 321622426⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨7500000, 0, 198120⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                     (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q564 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q561 q562 q563
                                   have q565 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q559 q560 q564
                                   have q566 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q536 q565 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                     (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                   have q567 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                   have q568 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q569 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                   have q570 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q568 q569
                                   have q571 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q7 q570)
                                   have q572 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q36 rfl
                                   have q573 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q17 rfl
                                   have q574 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q572 q573 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q575 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q567 q574 q571
                                   have q576 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                     (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q575
                                   have q577 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨582188325390257736187977333, 0, 16081121349999999⟩) rfl
                                   have q578 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨582188325390257736187977333, 0, 16081121349999999⟩) (⟨582188325390257736187977333, 0, 16081121349999999⟩) q36 rfl
                                   have q579 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨582188325390257736187977333, 0, 16081121349999999⟩) (⟨0, 16798403969300019414, 321622426⟩) q17 rfl
                                   have q580 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q578 q579 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q581 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q576 q577 q580
                                   have q583 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                   have q584 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
                                   have q585 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q36 rfl
                                   have q586 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                   have q587 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                                   have q588 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q36 rfl
                                   have q589 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                   have q590 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q36 rfl
                                   have q591 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q592 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q7 q7 q9 q9 q590 q591
                                   have q593 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q592 q7 q587 q9 q588 q589
                                   have q594 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q593 q593 q584 q584 q585 q586
                                   have q595 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨64, 0, 0⟩) rfl
                                   have q596 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q36 rfl
                                   have q597 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q594 q538 q595 q539 q596 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q598 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
                                   have q599 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
                                   have q600 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                   have q601 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                   have q602 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q603 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q601 q602 q93
                                   have q604 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q583 q597 q598 q599 q600 q603
                                   have q605 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q36 rfl
                                   have q606 := RankCircuits.Cash.L.posScaleD _ _ _ _ q598 q605 q243
                                   have q607 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                   have q608 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q36 rfl
                                   have q609 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000000) q608
                                   have q610 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q609 q605
                                   have q611 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 1 1000000) q610
                                   have q612 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q611 q59 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q613 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q612 (And.right (ssmall e))
                                   have q614 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q57) rfl
                                   have q615 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q600 q614 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q616 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q599 q615 (RankCircuits.Cash.L.packD _ _ q613)
                                   have q617 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q57 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                   have q618 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q267 q617 q93
                                   have q619 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q36 rfl
                                   have q620 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q57) rfl
                                   have q621 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q619 q620 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q622 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q598 q621 (RankCircuits.Cash.L.negD _ _ _ q618 q616)
                                   have q623 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6, 0, 0⟩) rfl
                                   have q624 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q17 rfl
                                   have q625 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q87) rfl
                                   have q626 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) q551 rfl
                                   have q627 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q96
                                   have q628 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q626 q625 q627
                                   have q629 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                     (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q96)
                                   have q630 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q624 q628 q629
                                   have q632 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                   have q633 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q57)
                                   have q634 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q632 q633
                                   have q635 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                   have q636 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q637 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q636 (@RankCircuits.Cash.Proof.azl ℝ q4 q96)
                                   have q638 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q635 q637 (@RankCircuits.Cash.Proof.azl ℝ q4 q96)
                                   have q640 := fun (q582 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                     (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q87))) 1) =>
                                     have q631 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q623 q630 q582 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q158 q604 q634 q638 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q63) q606 q622 q631
                                                                                                               (@Eq.refl Bool true) :)
                                   have q641 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q87 (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                                   have q642 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 5⟩) (⟨0, 1, 5⟩) rfl
                                   have q643 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q642 q641 q93
                                   have q644 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q556 q643 q93
                                   have q645 := RankCircuits.Cash.L.negD _ _ _ q644 (RankCircuits.Cash.L.refute _ _ q640)
                                   have q646 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                     (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q87))) RankCircuits.Cash.Proof.Kind.ge q645
                                   have q647 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨45000000, 0, 198120⟩) rfl
                                   have q648 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨45000000, 0, 198120⟩) (⟨0, 45000000, 198120⟩) q17 rfl
                                   have q649 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨45000000, 0, 198120⟩) (⟨0, 7500000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q87) rfl
                                   have q650 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 5⟩) (⟨45000000, 0, 198120⟩) (⟨0, 7500000, 198120⟩) q551 rfl
                                   let q651 := RankCircuits.Cash.Proof.leaf ⟨0, 7500000, 198120⟩ q87
                                   have q652 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 7500000, 198120⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q651
                                   have q653 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q650 q649 q652
                                   let q654 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 7500000, 198120⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q651
                                   have q655 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 45000000, 198120⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q654
                                   have q656 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q648 q653 q655
                                   have q657 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q646 q647 q656
                                   have q658 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                   have q659 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                   have q660 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q661 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q659 q660
                                   have q662 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q7 q661)
                                   have q663 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q659 q556 q93
                                   have q664 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q36 rfl
                                   have q665 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q17 rfl
                                   have q666 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q664 q665 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q667 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q658 q666 (RankCircuits.Cash.L.negD _ _ 1 q663 q662)
                                   have q668 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                   have q669 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q267 q668 q93
                                   have q670 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                     (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                     (RankCircuits.Cash.L.negD _ _ _ q669 q667)
                                   have q671 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨582188325390257736187977333, 0, 16081121349999999⟩) (⟨0, 582188325390257736187977333, 16081121349999999⟩) q36 rfl
                                   have q672 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨582188325390257736187977333, 0, 16081121349999999⟩) (⟨184782446328147366857, 0, 3537846696⟩) q17 rfl
                                   have q673 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q671 q672 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                   have q674 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q670 q577 q673
                                   have q675 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨0, 45000000, 198120⟩) (⟨184782446328147366857, 0, 3537846696⟩) (⟨16798404138598396987, 0, 321622426⟩) rfl
                                   have q676 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 582188325390257736187977333, 16081121349999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                     ⟨16798404138598396987, 0, 321622426⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q677 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q675 q676
                                   have q678 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 582188325390257736187977333, 16081121349999999⟩ RankCircuits.Cash.Proof.eps)
                                     (RankCircuits.Cash.Proof.leaf ⟨16798404138598396987, 0, 321622426⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q654
                                   have q679 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q677 q678
                                   have q680 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q657 q674 q679
                                   have q681 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨582188325390257736187977333, 0, 16081121349999999⟩) (⟨0, 582188325390257736187977333, 16081121349999999⟩) rfl
                                   have q682 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨0, 16798403969300019414, 321622426⟩) (⟨16798404138598396987, 0, 321622426⟩) (⟨169298377573, 0, 321622426⟩) rfl
                                   have q683 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q681 q682 (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                   have q684 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨169298377573, 0, 321622426⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q654
                                   have q685 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q683 q684
                                   have q686 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q581 q680 q685
                                   have q687 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q403 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q688 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q403 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                   have q689 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q403) q291 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q403) RankCircuits.Cash.Proof.z q291 q688
                                     (@RankCircuits.Cash.Proof.azl ℝ q4 q291)
                                   have q690 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q399 q293 q202 q687 q689
                                   have q691 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q688 q300 q93
                                   have q692 := RankCircuits.Cash.L.negD _ _ 4 q691 (RankCircuits.Cash.L.packD _ _ q690)
                                   have q693 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q403) rfl
                                   have q694 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q290) rfl
                                   let q695 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q290
                                   have q696 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q693 q694 (@RankCircuits.Cash.Proof.aj ℝ q4 q404 q695)
                                   have q697 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q326 q696 q692
                                   have q698 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q404 q695) RankCircuits.Cash.Proof.Kind.eq q697
                                   have q699 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 250000, 198120⟩) (⟨0, 250000, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q403) rfl
                                   have q700 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 250000, 198120⟩) (⟨125000, 0, 198120⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q290) rfl
                                   let q701 := RankCircuits.Cash.Proof.leaf ⟨0, 250000, 198120⟩ q403
                                   let q702 := RankCircuits.Cash.Proof.leaf ⟨125000, 0, 198120⟩ q290
                                   have q703 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q699 q700 (@RankCircuits.Cash.Proof.aj ℝ q4 q701 q702)
                                   have q704 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q686 (RankCircuits.Cash.Proof.heqMul _ _ _ q698 q703) (@RankCircuits.Cash.Proof.both ℝ _ _ q654 q701 q702 _ _ _
                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ q701) (@RankCircuits.Cash.Proof.left1 ℝ _ _ q651 q702 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q651 q702) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                     (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                   have q705 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                     (⟨0, 169620000000, 321622426⟩) (⟨169298377573, 0, 321622426⟩) (⟨0, 1, 0⟩) rfl
                                   let q706 := RankCircuits.Cash.Proof.leaf ⟨0, 2000000, 198120⟩ q330
                                   let q707 := RankCircuits.Cash.Proof.node q706 q701
                                   have q708 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q707
                                   have q709 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q705 (@RankCircuits.Cash.Proof.aj ℝ q4 q706 q701) q708
                                   have q710 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨7500000, 0, 198120⟩) (⟨0, 7500000, 198120⟩) rfl
                                   let q711 := RankCircuits.Cash.Proof.leaf ⟨500000, 0, 198120⟩ q349
                                   have q712 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q710 (@RankCircuits.Cash.Proof.azr ℝ q4 q711)
                                   let q713 := RankCircuits.Cash.Proof.node q651 q702
                                   have q714 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q712 (@RankCircuits.Cash.Proof.aj ℝ q4 q711 q713)
                                   have q715 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q707) (RankCircuits.Cash.Proof.node q711 q713)
                                   have q716 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q709 q714 q715
                                   have q717 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q566 q704 q716
                                   have q718 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q87 (⟨0, 4000000, 198120⟩) (⟨0, 7500000, 198120⟩) (⟨0, 11500000, 198120⟩) rfl
                                   let q719 := RankCircuits.Cash.Proof.leaf ⟨0, 11500000, 198120⟩ q87
                                   have q720 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q718 (@RankCircuits.Cash.Proof.aj ℝ q4 q719 q702)
                                   let q721 := RankCircuits.Cash.Proof.node q719 q702
                                   have q722 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q720 (@RankCircuits.Cash.Proof.aj ℝ q4 q711 q721)
                                   let q723 := RankCircuits.Cash.Proof.node q470 q499
                                   let q724 := RankCircuits.Cash.Proof.node q711 q721
                                   have q725 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q722 (@RankCircuits.Cash.Proof.aj ℝ q4 q723 q724)
                                   have q726 := @RankCircuits.Cash.Proof.aj ℝ q4 q469 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   let q727 := RankCircuits.Cash.Proof.node q469 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q728 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q726 (@RankCircuits.Cash.Proof.aj ℝ q4 q727 q707)
                                   have q729 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q727 q707) (RankCircuits.Cash.Proof.node q723 q724)
                                   have q730 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q728 q725 q729
                                   have q731 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q503 q717 q730
                                   have q732 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q400 (⟨0, 500000, 198120⟩) (⟨500000, 0, 198120⟩) rfl
                                   have q733 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q153 (⟨0, 1000000, 198120⟩) (⟨1000000, 0, 198120⟩) rfl
                                   have q734 := @RankCircuits.Cash.Proof.both ℝ _ q411 q185 q470 q499 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q732 q733 q93
                                   have q735 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q349 (⟨0, 500000, 198120⟩) (⟨500000, 0, 198120⟩) rfl
                                   have q736 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q290 (⟨0, 125000, 198120⟩) (⟨125000, 0, 198120⟩) rfl
                                   have q737 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q87 (⟨11500000, 0, 198120⟩) (⟨0, 11500000, 198120⟩) rfl
                                   have q738 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨125000, 0, 198120⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q739 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q737 q738
                                   have q740 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨125000, 0, 198120⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q741 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q739 q736 q740
                                   have q742 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q735 q741 q738
                                   have q743 := @RankCircuits.Cash.Proof.both ℝ _ q421 (RankCircuits.Cash.Proof.node q372 q447) q723 q724 RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf ⟨125000, 0, 198120⟩
                                     (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                     ⟨125000, 0, 198120⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q734 q742 q738
                                   have q744 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q330 (⟨2000000, 0, 198120⟩) (⟨0, 2000000, 198120⟩) rfl
                                   have q745 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q403 (⟨250000, 0, 198120⟩) (⟨0, 250000, 198120⟩) rfl
                                   have q746 := @RankCircuits.Cash.Proof.both ℝ _ q346 q410 q706 q701 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q744 q745 q93
                                   have q747 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q150 (⟨1000000, 0, 198120⟩) (⟨0, 1000000, 198120⟩) rfl
                                   have q748 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q749 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q747 q748
                                   have q750 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q751 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q749 q746 q750
                                   have q752 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨125000, 0, 198120⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                     (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                   have q753 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q751 q743 q752
                                   have q756 := fun (q1 : (¬3 ≤ q3 ^ 40 * t e :)) => have q261 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q260 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                     have q266 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q245 q265 (RankCircuits.Cash.L.packD _ _ q261) :); have q274 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q8 q273
                                     (RankCircuits.Cash.L.negD _ _ _ q269 q266) :); have q278 := (fun (q189 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q193 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) 5) =>
                                     RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q194 q6 q196 q276 _ _ _ _ (RankCircuits.Cash.L.refute _ _ q241) q244 q274 q189 (@Eq.refl Bool true) :); have q281 := (RankCircuits.Cash.L.negD _ _ _ q280
                                     (RankCircuits.Cash.L.refute _ _ q278) :); have q283 := (@RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node q282 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q281 :);
                                     have q288 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q283 q284 q287 :); have q317 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q288
                                     (RankCircuits.Cash.Proof.heqMul _ _ _ q307 q316) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q314 q311 _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q311 q312 _ _ q311
                                     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q192 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q311)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q314) (@RankCircuits.Cash.Proof.aj ℝ _ q311 _)) :);
                                     have q325 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q179 q188) q317 q324 :);
                                     have q426 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q325 q414 q425 :);
                                     have q452 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q147 q426 q451 :);
                                     have q754 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q452 q731 q753 :);
                                     have q755 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q23 q754 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q556 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
                                     (@Eq.refl Bool true)) q93) :); (RankCircuits.Cash.Proof.hfalse q755 :)
                                   exact Classical.byContradiction q756)
  have b : 1 ≤ U e := by (set_option backward.isDefEq.respectTransparency false in
                          let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          let q4 := e.s
                          let q5 := q4⁻¹
                          let q6 := RankCircuits.Cash.Proof.pre q5 20 RankCircuits.Cash.Proof.eps
                          let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                          let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
                          let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                          have q10 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q7
                          have q11 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                          have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q13 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q12 (@RankCircuits.Cash.Proof.azl ℝ q3 q7)
                          have q15 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                          have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 10 10 q15) rfl
                          let q18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 10 RankCircuits.Cash.Proof.eps)
                          have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 5 5 q15) rfl
                          let q21 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 5 RankCircuits.Cash.Proof.eps)
                          have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 4 1 q15) rfl
                          let q24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 4 RankCircuits.Cash.Proof.eps)
                          have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 2 2 q15) rfl
                          let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 2 RankCircuits.Cash.Proof.eps)
                          have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q5 _ _ _ 1 1 q15) rfl
                          have q30 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q3 q4)
                          let q36 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                          have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q38 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q37
                          have q39 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
                          have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q38 q39
                          have q42 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4)
                            (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (ssmall e))
                          have q43 := RankCircuits.Cash.L.negD _ _ 1 q37 (RankCircuits.Cash.L.packD _ _ q42)
                          have q45 := fun (q35 : q4 ≤ 0) => have q41 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q40 q35 :); have q44 := (RankCircuits.Cash.L.intersect _ 5 2
                            (RankCircuits.Cash.L.packD _ _ q41) q43 :); (RankCircuits.Cash.L.botD _ q44 :)
                          have q46 := fun (q29 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q5 1 RankCircuits.Cash.Proof.eps)) 6) => have q34 := (fun (q31 : 0 < q4⁻¹) =>
                            have q32 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q4 q4 _ _
                            (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) (@RankCircuits.Cash.Proof.normAtom ℝ _ q4) (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                            (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q31 :); have q33 := (RankCircuits.Cash.L.intersect _ 1 _
                            (RankCircuits.Cash.L.packD _ _ q32) q29 :); (RankCircuits.Cash.L.botD _ q33 :) :); (Or.elim (And.left (And.right q30)) q34 q45 :)
                          have q48 := fun (q26 : RankCircuits.Cash.L.D q27 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q46) (RankCircuits.Cash.L.refute _ _ q46) q26 rfl
                          have q50 := fun (q23 : RankCircuits.Cash.L.D q24 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q25 _ _ _ (RankCircuits.Cash.L.refute _ _ q48) (RankCircuits.Cash.L.refute _ _ q48) q23 rfl
                          have q52 := fun (q20 : RankCircuits.Cash.L.D q21 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q50) (RankCircuits.Cash.L.refute _ _ q46) q20 rfl
                          have q54 := fun (q17 : RankCircuits.Cash.L.D q18 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ (RankCircuits.Cash.L.refute _ _ q52) (RankCircuits.Cash.L.refute _ _ q52) q17 rfl
                          have q56 := fun (q14 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ _ _ (RankCircuits.Cash.L.refute _ _ q54) (RankCircuits.Cash.L.refute _ _ q54) q14 rfl
                          have q57 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                          have q58 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q5 1 _ q27 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q5 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)) q28) q25
                          have q59 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q22
                          have q60 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q59 q19
                          have q61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q60 q16
                          have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q63 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q61 q62) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q67 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                          have q68 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q65 q66 q67
                          have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q75 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                          have q76 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                          have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                            (⟨1, 0, 0⟩) rfl
                          have q78 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                          have q79 := RankCircuits.Cash.L.log2Upper _ _ q76 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q77 q78)
                          have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q15 rfl
                          have q81 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                          have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q81 rfl
                          have q83 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q80 q82 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q84 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q75 q83 (RankCircuits.Cash.L.packD _ _ q79)
                          have q85 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                            (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q84
                          have q86 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨427504694996232486039, 0, 22321249999⟩) rfl
                          have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 22321249999⟩) (⟨427504694996232486039, 0, 22321249999⟩) q15 rfl
                          have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 22321249999⟩) (⟨0, 493407116022480, 17856⟩) q81 rfl
                          have q89 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q87 q88 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q90 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q85 q86 q89
                          have q91 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q4))
                          have q92 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Real.log q4)
                          let q93 := RankCircuits.Cash.Proof.pre (Real.log q4) 1 RankCircuits.Cash.Proof.eps
                          have q94 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q95 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Real.log q5)
                          let q96 := RankCircuits.Cash.Proof.pre (Real.log q5) 1 RankCircuits.Cash.Proof.eps
                          have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          let q98 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q93
                          have q99 := @RankCircuits.Cash.Proof.ajs ℝ q3 q98 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q96)
                          have q100 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q92 q94) (RankCircuits.Cash.Proof.normNeg _ _ _ q95 q97) q99
                          have q101 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q100 q91
                          have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q96 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q104 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q102 q103 q67
                          have q105 := RankCircuits.Cash.L.negD _ _ 4 q104 (RankCircuits.Cash.L.packD _ _ q101)
                          let q106 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q96
                          let q107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q93
                          have q108 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q106 q107) RankCircuits.Cash.Proof.Kind.eq q105
                          have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q96) rfl
                          have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q93) rfl
                          have q111 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q112 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q90 (RankCircuits.Cash.Proof.heqMul _ _ _ q108 q111) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          have q113 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q21
                          have q114 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q18
                          let q115 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q21) 1 RankCircuits.Cash.Proof.eps
                          have q116 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q115 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q117 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q115 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q118 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q18) 1 RankCircuits.Cash.Proof.eps
                          let q119 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q118
                          have q120 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q117 (@RankCircuits.Cash.Proof.azr ℝ q3 q119)
                          have q121 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q113 q114 q19 q116 q120
                          have q122 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q121)
                          have q123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q118) (@Eq.refl Bool true)
                          have q124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q115) (@Eq.refl Bool true)
                          let q125 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q118
                          let q126 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q115
                          have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q123 q124 (@RankCircuits.Cash.Proof.aj ℝ q3 q125 q126)
                          have q128 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 17856⟩) rfl
                          have q129 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                          have q130 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                          have q131 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨15625, 0, 0⟩) rfl
                          have q132 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                          have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q132 rfl
                          have q134 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                          have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q134 (@Eq.refl Bool true)
                          have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                          have q137 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q138 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q136 q137
                          have q139 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q76 q129 q130 q131 q133 q135 q138 (@Eq.refl Bool true)
                          have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q81 rfl
                          have q141 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                          have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q141 (@Eq.refl Bool true)
                          have q143 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q144 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q142 q140 q143
                          have q145 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q128 q144 (RankCircuits.Cash.L.packD _ _ q139)
                          have q146 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q145
                          have q147 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨20, 0, 0⟩) rfl
                          have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨20, 0, 0⟩) (⟨0, 4975520, 17856⟩) q81 rfl
                          have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) q141 rfl
                          have q150 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 4975520, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q151 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q149 q148 q150
                          have q152 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q146 q147 q151
                          have q153 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q122 q127) q152 (@RankCircuits.Cash.Proof.both ℝ _ q125 q126 _ _ _ _ _
                            (@RankCircuits.Cash.Proof.aj ℝ _ q125 _) (@RankCircuits.Cash.Proof.aj ℝ _ q126 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          let q154 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 22321249999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q96)
                          let q155 := RankCircuits.Cash.Proof.node q125 (RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q156 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨0, 493407116022480, 17856⟩) (⟨0, 4975520, 17856⟩) (⟨0, 493407120998000, 17856⟩) rfl
                          let q157 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q93
                          have q158 := @RankCircuits.Cash.Proof.aj ℝ q3 q157 (RankCircuits.Cash.Proof.leaf ⟨0, 493407120998000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q159 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q156 q158
                          let q160 := RankCircuits.Cash.Proof.node q157 (RankCircuits.Cash.Proof.leaf ⟨0, 493407120998000, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q161 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q159 (@RankCircuits.Cash.Proof.aj ℝ q3 q126 q160)
                          have q162 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q154 q155) (RankCircuits.Cash.Proof.node q126 q160)
                          have q163 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q154 q155) q161 q162
                          have q164 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q112 q153 q163
                          have q165 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                          have q166 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q118 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q118 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q168 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q118
                          have q169 := @RankCircuits.Cash.Proof.left0 ℝ _ q168 q9 q125 RankCircuits.Cash.Proof.z q9 q167 (@RankCircuits.Cash.Proof.azl ℝ q3 q9)
                          have q170 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q114 q10 q16 q166 q169
                          have q171 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q167 q72 q67
                          have q172 := RankCircuits.Cash.L.negD _ _ 4 q171 (RankCircuits.Cash.L.packD _ _ q170)
                          have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q118) rfl
                          have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q8) rfl
                          let q175 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q8
                          have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q173 q174 (@RankCircuits.Cash.Proof.aj ℝ q3 q119 q175)
                          have q177 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q165 q176 q172
                          have q178 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q119 q175) RankCircuits.Cash.Proof.Kind.eq q177
                          have q179 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q118) rfl
                          have q180 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q8) rfl
                          have q181 := @RankCircuits.Cash.Proof.mulL ℝ _ q119 q175 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q168 q9 (RankCircuits.Cash.Proof.node q168 q9) q179 q180
                            (@RankCircuits.Cash.Proof.aj ℝ q3 q168 q9)
                          have q182 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q27
                          have q183 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q24
                          let q184 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q27) 1 RankCircuits.Cash.Proof.eps
                          have q185 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q184 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q186 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q184 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q187 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q24) 1 RankCircuits.Cash.Proof.eps
                          let q188 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q187
                          have q189 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q186 (@RankCircuits.Cash.Proof.azr ℝ q3 q188)
                          have q190 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q182 q183 q25 q185 q189
                          have q191 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q190)
                          have q192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q187) (@Eq.refl Bool true)
                          have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q184) (@Eq.refl Bool true)
                          let q194 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q184
                          have q195 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q187) q194
                          have q196 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q192 q193 q195
                          let q198 := RankCircuits.Cash.Proof.node q106 (RankCircuits.Cash.Proof.node q188 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q115))
                          have q199 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q5) q95
                          have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q187 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q201 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q115)
                          have q202 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q200 q201
                          have q203 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q102 q202 q201
                          have q204 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q183 q199 q113 q22 (@RankCircuits.Cash.Proof.ajs ℝ q3 q188 q106) q203
                          have q205 := @RankCircuits.Cash.L.weaken ℝ _ q21 1 3 rfl (RankCircuits.Cash.L.refute _ _ q52)
                          have q206 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q187 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q207 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q115 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q208 := @RankCircuits.Cash.Proof.both ℝ _ q188 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q115) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q187) (RankCircuits.Cash.Proof.leaf
                            ⟨1, 0, 0⟩ q115) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q206 q207 q67
                          have q209 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q97 q208 q67
                          have q211 := fun (q197 : RankCircuits.Cash.L.D q198 3) => RankCircuits.Cash.L.orClash _ _ _ _ q204 q205 (RankCircuits.Cash.L.negD _ _ _ q209 q197)
                          have q212 := @RankCircuits.Cash.L.unpackD ℝ q3 q198 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q211)
                          have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q96) rfl
                          have q214 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q187) rfl
                          have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q115) rfl
                          let q216 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q187
                          let q217 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q115
                          have q218 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q214 q215 (@RankCircuits.Cash.Proof.aj ℝ q3 q216 q217)
                          let q219 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q96
                          have q220 := @RankCircuits.Cash.Proof.aj ℝ q3 q219 (RankCircuits.Cash.Proof.node q216 q217)
                          have q221 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q213 q218 q220
                          have q222 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q187 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                          have q223 := @RankCircuits.Cash.Proof.right0 ℝ _ q216 q217 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q187) RankCircuits.Cash.Proof.z q217 q222 (@RankCircuits.Cash.Proof.azl ℝ q3 q217)
                          have q224 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q223 (@RankCircuits.Cash.Proof.aj ℝ q3 q217 q194)
                          have q225 := @RankCircuits.Cash.Proof.aj ℝ q3 q219 (RankCircuits.Cash.Proof.node q217 q194)
                          have q226 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q224 q225
                          have q227 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q191 q196) (RankCircuits.Cash.Proof.heqMul _ _ _ q212 q221) q226
                          have q228 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q178 q181) q227 (@RankCircuits.Cash.Proof.both ℝ _ q168 q9 q219 _ _ _ _
                            (@RankCircuits.Cash.Proof.ajs ℝ _ q168 q219) (@RankCircuits.Cash.Proof.right0 ℝ _ q217 q194 q9 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q9 q217) (@RankCircuits.Cash.Proof.aj ℝ _ _ q194))
                            (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          have q229 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q96 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q230 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q96 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q231 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q184)
                          have q232 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q230 q231
                          have q233 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q199 q182 q28 q229 q232
                          have q234 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q184 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q235 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q96) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q184) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q96) (RankCircuits.Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q184) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q230 q234 q67
                          have q236 := RankCircuits.Cash.L.negD _ _ 4 q235 (RankCircuits.Cash.L.packD _ _ q233)
                          have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q96) rfl
                          have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q184) rfl
                          let q239 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q184
                          have q240 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q237 q238 (@RankCircuits.Cash.Proof.aj ℝ q3 q106 q239)
                          have q241 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q165 q240 q236
                          have q242 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q106 q239) RankCircuits.Cash.Proof.Kind.eq q241
                          have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q96) rfl
                          have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q184) rfl
                          have q245 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q96) (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q184)
                          have q246 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q243 q244 q245
                          have q248 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl
                          have q249 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q15 rfl
                          have q250 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩)
                            (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                          have q251 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
                          have q252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q15 rfl
                          have q253 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩)
                            (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                          have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q15 rfl
                          have q255 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                            (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q256 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q76 q76 q130 q130 q254 q255
                          have q257 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q256 q76 q251 q130 q252 q253
                          have q258 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q257 q257 q248 q248 q249 q250
                          have q259 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨64, 0, 0⟩) rfl
                          have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q15 rfl
                          have q261 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q258 q129 q259 q131 q260 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                          have q262 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999999⟩) rfl
                          have q263 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1000000, 0, 0⟩) rfl
                          have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                          have q265 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩)
                            (⟨6, 0, 0⟩) rfl
                          have q266 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q267 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q266 q265 q67
                          have q268 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q11 q261 q262 q263 q264 q267
                          have q269 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q15 rfl
                          have q270 := RankCircuits.Cash.L.posScaleD _ _ _ _ q262 q269 q57
                          have q271 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                          have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q15 rfl
                          have q273 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 1000000) q272
                          have q274 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q273 q269
                          have q275 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 1 1000000) q274
                          have q276 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q275 q38 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q277 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q276 (And.right (ssmall e))
                          have q278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q36) rfl
                          have q279 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q264 q278 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q280 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q263 q279 (RankCircuits.Cash.L.packD _ _ q277)
                          have q281 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q36 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                          have q282 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q65 q281 q67
                          have q283 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q15 rfl
                          have q284 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q36) rfl
                          have q285 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q283 q284 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q286 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q262 q285 (RankCircuits.Cash.L.negD _ _ _ q282 q280)
                          have q287 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q4) q92
                          have q288 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                          have q289 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
                          have q290 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q288 q289
                          have q291 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q292 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩)
                            (⟨0, 6, 0⟩) rfl
                          have q293 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q292 (@RankCircuits.Cash.Proof.azr ℝ q3 q107)
                          have q294 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q291 q293 (@RankCircuits.Cash.Proof.azl ℝ q3 q107)
                          have q296 := fun (q247 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q107 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q287 q268 q290 q294 1 _ _ _
                            (RankCircuits.Cash.L.packD _ _ q42) q270 q286 q247 (@Eq.refl Bool true)
                          have q297 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q291 (@RankCircuits.Cash.Proof.both ℝ _ q107 _ q98 _ _ _ _ q94 q292 q67) q67
                          have q298 := RankCircuits.Cash.L.negD _ _ _ q297 (RankCircuits.Cash.L.refute _ _ q296)
                          have q299 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q98 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) RankCircuits.Cash.Proof.Kind.ge q298
                          have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) q141 rfl
                          have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q93) rfl
                          have q302 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨20, 0, 0⟩) (⟨0, 120, 0⟩) q81 rfl
                          have q303 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q301 q302 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          let q304 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q93
                          have q305 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q304 (RankCircuits.Cash.Proof.leaf ⟨0, 120, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                          have q306 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q300 q303 q305
                          have q307 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q299 q147 q306
                          have q308 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                          have q309 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                          have q310 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q311 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q309 q310
                          have q312 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q76 q311)
                          have q313 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                            (⟨0, 1, 0⟩) rfl
                          have q314 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q309 q313 q67
                          have q315 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q15 rfl
                          have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q81 rfl
                          have q317 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q315 q316 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q318 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q308 q317 (RankCircuits.Cash.L.negD _ _ 1 q314 q312)
                          have q319 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                          have q320 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q65 q319 q67
                          have q321 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                            (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                            (RankCircuits.Cash.L.negD _ _ _ q320 q318)
                          have q322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 22321249999⟩) (⟨0, 427504694996232486039, 22321249999⟩) q15 rfl
                          have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 22321249999⟩) (⟨493407123140840, 0, 17856⟩) q81 rfl
                          have q324 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q322 q323 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          have q325 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q321 q86 q324
                          have q326 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 22321249999⟩ RankCircuits.Cash.Proof.eps)
                          have q327 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨0, 120, 0⟩) (⟨493407123140840, 0, 17856⟩) (⟨493407120998000, 0, 17856⟩) rfl
                          have q328 := @RankCircuits.Cash.Proof.aj ℝ q3 q304 (RankCircuits.Cash.Proof.leaf ⟨493407120998000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q329 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q327 q328
                          let q330 := RankCircuits.Cash.Proof.node q304 (RankCircuits.Cash.Proof.leaf ⟨493407120998000, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q331 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 22321249999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                            ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q330
                          have q332 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q326 q329 q331
                          have q333 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q307 q325 q332
                          have q334 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q242 q246) q333 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q330 _ _ _
                            (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q330) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                          have q335 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q96 (⟨0, 4, 0⟩) (⟨0, 16, 0⟩) (⟨0, 20, 0⟩) rfl
                          let q336 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q96
                          have q337 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 22321249999⟩ RankCircuits.Cash.Proof.eps) q336
                          have q338 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q335 q337
                          have q339 := @RankCircuits.Cash.Proof.aj ℝ q3 q168 (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          let q340 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 22321249999⟩ RankCircuits.Cash.Proof.eps) q336
                          let q341 := RankCircuits.Cash.Proof.node q168 (RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                            ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                          have q342 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q338 q339 (@RankCircuits.Cash.Proof.aj ℝ q3 q340 q341)
                          have q343 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q184 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                          have q344 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q184) q330 q194 RankCircuits.Cash.Proof.z q330 q343 (@RankCircuits.Cash.Proof.azl ℝ q3 q330)
                          let q345 := RankCircuits.Cash.Proof.node q9 q217
                          have q346 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q344 (@RankCircuits.Cash.Proof.aj ℝ q3 q345 q330)
                          have q347 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q340 q341) (RankCircuits.Cash.Proof.node q345 q330)
                          have q348 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q342 q346 q347
                          have q349 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q228 q334 q348
                          have q350 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨427504694996232486039, 0, 22321249999⟩) (⟨0, 427504694996232486039, 22321249999⟩) rfl
                          have q351 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q96 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                          have q352 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q350 q351 q67
                          have q353 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q118 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                          have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                          have q355 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q353 q354 q67
                          have q356 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q352 q355 q67
                          have q357 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q115 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                          have q358 := @RankCircuits.Cash.Proof.right1 ℝ _ q9 q217 q126 RankCircuits.Cash.Proof.z q9 q357 (@RankCircuits.Cash.Proof.azr ℝ q3 q9)
                          have q359 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q93 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                          have q360 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                            (⟨0, 493407120998000, 17856⟩) (⟨493407120998000, 0, 17856⟩) rfl
                          have q361 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q359 q360 q67
                          have q362 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q358 q361 (@RankCircuits.Cash.Proof.azr ℝ q3 q9)
                          have q363 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q154 q155) (RankCircuits.Cash.Proof.node q126 q160) (RankCircuits.Cash.Proof.node q340 q341)
                            (RankCircuits.Cash.Proof.node q345 q330) RankCircuits.Cash.Proof.z q9 q9 q356 q362 (@RankCircuits.Cash.Proof.azl ℝ q3 q9)
                          have q364 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q164 q349 q363
                          have q365 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q367 := fun (q1 : ¬1 ≤ U e) => have q64 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q63 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                            have q69 := (RankCircuits.Cash.L.negD _ _ 1 q68 (RankCircuits.Cash.L.packD _ _ q64) :); have q71 := (fun (q2 : RankCircuits.Cash.L.D q9 5) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q10 q11 q13
                            (@RankCircuits.Cash.Proof.azr ℝ q3 q9) _ _ 2 _ (RankCircuits.Cash.L.refute _ _ q56) q57 q69 q2 rfl :); have q73 := (RankCircuits.Cash.L.negD _ _ _ q72 (RankCircuits.Cash.L.refute _ _ q71) :);
                            have q74 := (@RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8) RankCircuits.Cash.Proof.Kind.gt q73 :);
                            have q366 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q74 q364 q365 :); (RankCircuits.Cash.Proof.hfalse q366 :)
                          exact Classical.byContradiction q367)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q87 := fun (q1 : (¬(1 - e.s ^ 40) * (2 * U e * (1 + t e) + T.w i) ≤ t e * (2 * U e) :)) => have q3 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q4 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q5 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q6 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q7 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q8 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q9 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q10 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q11 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q12 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q13 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q14 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q15 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q16 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q17 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q18 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q19 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q20 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q21 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q22 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q23 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q24 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q25 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q26 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q27 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q28 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q29 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q30 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q31 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q32 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q33 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q34 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q35 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q36 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q37 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q38 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q39 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q40 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q41 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q42 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q43 : (0 : ℝ) < (T.w i) := ((@w_pos e Z T i) :); have q44 : ((T.w i) : ℝ) ≤ 1 := ((And.right (@range e Z T i)) :); have q45 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q46 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q47 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q48 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q49 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q50 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q51 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q52 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q53 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q54 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q55 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q56 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q57 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q58 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q59 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q60 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q61 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q62 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q63 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q64 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q65 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q66 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q67 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q68 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q69 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q70 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q71 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q72 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q73 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q74 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q75 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q76 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q77 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q78 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q79 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q80 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q81 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q82 : (0 : ℝ) < e.s := ((Dial.s_pos e) :);
     have q83 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q84 : (0 : ℝ) < e.s := ((Dial.s_pos e) :); have q85 : ((t e * (2 * U e)) : ℝ) < ((1 - e.s ^ 40) * (2 * U e * (1 + t e) + T.w i) :) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr q3) (sub_pos.mpr q4)) (mul_pos (sub_pos.mpr q5) (sub_pos.mpr q6))) (sub_pos.mpr q7)) (mul_pos (mul_pos (mul_pos
                        (sub_pos.mpr q8) (sub_pos.mpr q9)) (mul_pos (sub_pos.mpr q10) (sub_pos.mpr q11))) (sub_pos.mpr q12))) (mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr q13) (sub_pos.mpr q14)) (mul_pos (sub_pos.mpr q15)
                        (sub_pos.mpr q16))) (sub_pos.mpr q17)) (mul_pos (mul_pos (mul_pos (sub_pos.mpr q18) (sub_pos.mpr q19)) (mul_pos (sub_pos.mpr q20) (sub_pos.mpr q21))) (sub_pos.mpr q22)))) (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
                        (sub_pos.mpr q23) (sub_pos.mpr q24)) (mul_pos (sub_pos.mpr q25) (sub_pos.mpr q26))) (sub_pos.mpr q27)) (mul_pos (mul_pos (mul_pos (sub_pos.mpr q28) (sub_pos.mpr q29)) (mul_pos (sub_pos.mpr q30) (sub_pos.mpr q31)))
                        (sub_pos.mpr q32))) (mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr q33) (sub_pos.mpr q34)) (mul_pos (sub_pos.mpr q35) (sub_pos.mpr q36))) (sub_pos.mpr q37)) (mul_pos (mul_pos (mul_pos (sub_pos.mpr q38)
                        (sub_pos.mpr q39)) (mul_pos (sub_pos.mpr q40) (sub_pos.mpr q41))) (sub_pos.mpr q42))))) (sub_pos.mpr q43)) + q44 + 4 * b + 2 * (mul_pos (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr b))
                        (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr q45) (sub_pos.mpr q46)) (mul_pos (sub_pos.mpr q47) (sub_pos.mpr q48))) (sub_pos.mpr q49)) (mul_pos (mul_pos (mul_pos (sub_pos.mpr q50)
                        (sub_pos.mpr q51)) (mul_pos (sub_pos.mpr q52) (sub_pos.mpr q53))) (sub_pos.mpr q54))) (mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr q55) (sub_pos.mpr q56)) (mul_pos (sub_pos.mpr q57) (sub_pos.mpr q58)))
                        (sub_pos.mpr q59)) (mul_pos (mul_pos (mul_pos (sub_pos.mpr q60) (sub_pos.mpr q61)) (mul_pos (sub_pos.mpr q62) (sub_pos.mpr q63))) (sub_pos.mpr q64)))) (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr q65)
                        (sub_pos.mpr q66)) (mul_pos (sub_pos.mpr q67) (sub_pos.mpr q68))) (sub_pos.mpr q69)) (mul_pos (mul_pos (mul_pos (sub_pos.mpr q70) (sub_pos.mpr q71)) (mul_pos (sub_pos.mpr q72) (sub_pos.mpr q73))) (sub_pos.mpr q74)))
                        (mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr q75) (sub_pos.mpr q76)) (mul_pos (sub_pos.mpr q77) (sub_pos.mpr q78))) (sub_pos.mpr q79)) (mul_pos (mul_pos (mul_pos (sub_pos.mpr q80) (sub_pos.mpr q81)) (mul_pos
                        (sub_pos.mpr q82) (sub_pos.mpr q83))) (sub_pos.mpr q84)))))) + q85 + 2 * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr b))) (sub_nonneg.mpr a)) : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q87)

set_option maxHeartbeats 4000000 in
theorem side_eps (i) : e.eps^2 ≤ T.side i := by
  have a : e.eps/2 ≤ t e * T.side i := by
    have : 1/2 ≤ 1-e.s^40 := by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q3 := e.s
                                 let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 let q6 := RankCircuits.Cash.Proof.pre q3 40 RankCircuits.Cash.Proof.eps
                                 let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                 let q8 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps
                                 let q9 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                 let q10 := RankCircuits.Cash.Proof.node q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q11 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q7
                                 have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                 have q13 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q7 (RankCircuits.Cash.Proof.leaf
                                   ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q7 q12 (@RankCircuits.Cash.Proof.azl ℝ q5 q7)
                                 have q14 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
                                 have q15 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                 have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q15 rfl
                                 have q17 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                                 have q18 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q14 q16 (RankCircuits.Cash.L.packD _ _ q17)
                                 have q19 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                                 have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q15 rfl
                                 have q21 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q20
                                 have q22 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q21 q16
                                 have q23 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 2) q22
                                 have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 2 2 q15) rfl
                                 have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q3 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q3 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q3))
                                   (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ q3 _ _ _ 1 1 q15) rfl)) q24
                                 have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 4 1 q15) rfl
                                 have q27 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q25 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q26
                                 have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 5 5 q15) rfl
                                 have q29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q28
                                 have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 10 10 q15) rfl
                                 have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q30
                                 have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 20 20 q15) rfl
                                 have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q32
                                 have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q33 q34) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q38 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                 have q39 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q36 q37 q38
                                 have q40 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                 have q41 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q7
                                 have q42 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ RankCircuits.Cash.Proof.eps)
                                   (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q7) q40 q41
                                 have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q23 (RankCircuits.Cash.Proof.normNeg _ _ _ q35 q39) q42
                                 have q45 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q12 q34 q38
                                 have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                 have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q6) rfl
                                 have q49 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q48 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q52 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q36 q51 q38
                                 have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q15 rfl
                                 have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q6) rfl
                                 have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q53 q54 q41
                                 have q57 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
                                 have q58 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q60 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q57 q58 q14 q19 q47 q59
                                 have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q62 := @RankCircuits.Cash.Proof.left1 ℝ _ q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q9 q61 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
                                 have q66 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                 have q67 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                 have q68 := RankCircuits.Cash.L.log2Upper _ _ q58 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q59 q67)
                                 have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q15 rfl
                                 have q70 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q70 rfl
                                 have q72 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q69 q71 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q73 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q66 q72 (RankCircuits.Cash.L.packD _ _ q68)
                                 have q74 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q73
                                 have q75 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨34157478351801343203423, 0, 892849999999⟩) rfl
                                 have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨34157478351801343203423, 0, 892849999999⟩) (⟨34157478351801343203423, 0, 892849999999⟩) q15 rfl
                                 have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨34157478351801343203423, 0, 892849999999⟩) (⟨0, 985576479125634, 17856⟩) q70 rfl
                                 have q78 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q76 q77 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q79 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q74 q75 q78
                                 have q80 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 17856⟩) rfl
                                 have q81 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q82 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨15625, 0, 0⟩) rfl
                                 have q83 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q83 rfl
                                 have q85 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q85 (@Eq.refl Bool true)
                                 have q87 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                 have q88 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q89 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q58 q81 q19 q82 q84 q86 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q87 q88) (@Eq.refl Bool true)
                                 have q90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q70 rfl
                                 have q91 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q91 (@Eq.refl Bool true)
                                 have q93 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q94 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q92 q90 q93
                                 have q95 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q80 q94 (RankCircuits.Cash.L.packD _ _ q89)
                                 have q96 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q95
                                 have q97 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨40, 0, 0⟩) rfl
                                 have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨40, 0, 0⟩) (⟨0, 9951040, 17856⟩) q70 rfl
                                 have q99 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) (⟨40, 0, 0⟩) q91 rfl
                                 have q100 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 9951040, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q101 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q99 q98 q100
                                 have q102 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q96 q97 q101
                                 have q103 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 985576479125634, 17856⟩) (⟨0, 9951040, 17856⟩) (⟨0, 985576489076674, 17856⟩) rfl
                                 have q104 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨34157478351801343203423, 0, 892849999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q105 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨34157478351801343203423, 0, 892849999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                   ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf
                                   ⟨0, 985576489076674, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q106 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q104 q103 q105
                                 have q107 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q79 q102 q106
                                 have q108 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 20 RankCircuits.Cash.Proof.eps))
                                 let q109 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 20 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                 have q110 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q109 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q109 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q112 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q109
                                 let q113 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q109
                                 have q114 := @RankCircuits.Cash.Proof.left1 ℝ _ q9 q112 q113 RankCircuits.Cash.Proof.z q9 q111 (@RankCircuits.Cash.Proof.azr ℝ q5 q9)
                                 have q115 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q108 q11 q32 q110 q114
                                 have q116 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q115)
                                 have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q8) (@Eq.refl Bool true)
                                 have q118 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q109) (@Eq.refl Bool true)
                                 let q119 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                                 have q120 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q117 q118 (@RankCircuits.Cash.Proof.aj ℝ q5 q119 q113)
                                 let q121 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 2 RankCircuits.Cash.Proof.eps)
                                 have q122 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q121
                                 let q123 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 4 RankCircuits.Cash.Proof.eps)
                                 have q124 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q123
                                 let q125 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q121) 1 RankCircuits.Cash.Proof.eps
                                 have q126 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q125 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q127 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q125 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q128 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q123) 1 RankCircuits.Cash.Proof.eps
                                 let q129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q128
                                 have q130 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q127 (@RankCircuits.Cash.Proof.azr ℝ q5 q129)
                                 have q131 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q122 q124 q24 q126 q130
                                 have q132 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q131)
                                 have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q128) (@Eq.refl Bool true)
                                 have q134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q125) (@Eq.refl Bool true)
                                 let q135 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q128
                                 let q136 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q125
                                 have q137 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q133 q134 (@RankCircuits.Cash.Proof.aj ℝ q5 q135 q136)
                                 have q138 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q116 q120) (RankCircuits.Cash.Proof.heqMul _ _ _ q132 q137)
                                   (@RankCircuits.Cash.Proof.both ℝ _ q119 q113 q135 q136 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q119 q135) (@RankCircuits.Cash.Proof.aj ℝ _ q113 q136) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 have q139 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                 have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                 have q141 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q142 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q140 q141
                                 have q143 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q58 q142)
                                 have q144 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q140 q61 q38
                                 have q145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q15 rfl
                                 have q146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q70 rfl
                                 have q147 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q145 q146 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q148 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q139 q147 (RankCircuits.Cash.L.negD _ _ 1 q144 q143)
                                 have q149 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                 have q150 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q36 q149 q38
                                 have q151 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                                   (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                                   (RankCircuits.Cash.L.negD _ _ _ q150 q148)
                                 have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨34157478351801343203423, 0, 892849999999⟩) (⟨0, 34157478351801343203423, 892849999999⟩) q15 rfl
                                 have q153 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨34157478351801343203423, 0, 892849999999⟩) (⟨985576493344497, 0, 17856⟩) q70 rfl
                                 have q154 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q152 q153 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q155 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q151 q75 q154
                                 have q156 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q138 q155 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                   (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                 have q157 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨34157478351801343203423, 0, 892849999999⟩) (⟨0, 34157478351801343203423, 892849999999⟩) rfl
                                 have q158 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q159 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q157 q158
                                 have q160 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 985576489076674, 17856⟩) (⟨985576493344497, 0, 17856⟩) (⟨239, 0, 0⟩) rfl
                                 let q161 := RankCircuits.Cash.Proof.node q119 q135
                                 have q162 := @RankCircuits.Cash.Proof.aj ℝ q5 q161 (RankCircuits.Cash.Proof.leaf ⟨239, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q163 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q160 q162
                                 let q164 := RankCircuits.Cash.Proof.node q161 (RankCircuits.Cash.Proof.leaf ⟨239, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q165 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q164
                                 have q166 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q159 q163 q165
                                 have q167 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q164) (RankCircuits.Cash.Proof.node q113 q136)
                                 have q168 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q166 q167
                                 have q169 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q107 q156 q168
                                 let q170 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 5 RankCircuits.Cash.Proof.eps)
                                 have q171 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q170
                                 have q172 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 10 RankCircuits.Cash.Proof.eps))
                                 let q173 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q170) 1 RankCircuits.Cash.Proof.eps
                                 have q174 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q173 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q175 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q173 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q176 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q3 10 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
                                 let q177 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q176
                                 have q178 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q175 (@RankCircuits.Cash.Proof.azr ℝ q5 q177)
                                 have q179 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q171 q172 q28 q174 q178
                                 have q180 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q179)
                                 have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q176) (@Eq.refl Bool true)
                                 have q182 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q173) (@Eq.refl Bool true)
                                 have q183 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q176) (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q173)
                                 have q184 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q181 q182 q183
                                 have q185 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q176 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q186 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q176 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q187 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q109)
                                 have q188 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q186 q187
                                 have q189 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q172 q108 q30 q185 q188
                                 have q190 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q191 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q176) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q109) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q176)
                                   (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q109) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q186 q190 q38
                                 have q192 := RankCircuits.Cash.L.negD _ _ 4 q191 (RankCircuits.Cash.L.packD _ _ q189)
                                 have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q176) rfl
                                 have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q109) rfl
                                 let q195 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q109
                                 have q196 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q193 q194 (@RankCircuits.Cash.Proof.aj ℝ q5 q177 q195)
                                 have q197 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q14 q196 q192
                                 have q198 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q177 q195) RankCircuits.Cash.Proof.Kind.eq q197
                                 have q199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q176) rfl
                                 have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q109) rfl
                                 have q201 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q176) q112
                                 have q202 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q199 q200 q201
                                 have q203 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q180 q184) (RankCircuits.Cash.Proof.heqMul _ _ _ q198 q202) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ q112 _
                                   (@RankCircuits.Cash.Proof.right0 ℝ _ _ q112 _ _ q112 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q176 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q112)) (@RankCircuits.Cash.Proof.aj ℝ _ q112 _))
                                 let q205 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                 let q206 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q205
                                 let q207 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q206) 1 RankCircuits.Cash.Proof.eps
                                 let q208 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q207
                                 let q209 := RankCircuits.Cash.Proof.node q129 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q173) q208)
                                 have q210 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q206
                                 have q211 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q128 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q212 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q207 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q213 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q173
                                 have q214 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q212 (@RankCircuits.Cash.Proof.azr ℝ q5 q213)
                                 have q215 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q211 q214 (@RankCircuits.Cash.Proof.azl ℝ q5 q213)
                                 have q216 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q124 q210 q171 q26 (@RankCircuits.Cash.Proof.aj ℝ q5 q129 q208) q215
                                 have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q3 _ _ _ 1 1 q15) rfl
                                 have q221 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q38
                                 have q222 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q221 (@RankCircuits.Cash.Proof.azr ℝ q5 q206)
                                 have q223 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q222 (And.left (ssmall e))
                                 have q225 := fun (q219 : RankCircuits.Cash.L.D q121 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q220 1 1 _ (RankCircuits.Cash.L.packD _ _ q223) (RankCircuits.Cash.L.packD _ _ q223) q219 rfl
                                 have q227 := fun (q218 : RankCircuits.Cash.L.D q123 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _ (RankCircuits.Cash.L.refute _ _ q225) (RankCircuits.Cash.L.refute _ _ q225) q218 rfl
                                 have q229 := fun (q217 : RankCircuits.Cash.L.D q170 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ 1 _ (RankCircuits.Cash.L.refute _ _ q227) (RankCircuits.Cash.L.packD _ _ q223) q217 rfl
                                 have q230 := @RankCircuits.Cash.L.weaken ℝ _ q170 1 3 rfl (RankCircuits.Cash.L.refute _ _ q229)
                                 have q231 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q232 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q173 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q233 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q207 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q234 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q173) q208 q213 (RankCircuits.Cash.Proof.leaf
                                   ⟨0, 1, 0⟩ q207) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q232 q233 q38
                                 have q235 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q231 q234 q38
                                 have q237 := fun (q204 : RankCircuits.Cash.L.D q209 3) => RankCircuits.Cash.L.orClash _ _ _ _ q216 q230 (RankCircuits.Cash.L.negD _ _ _ q235 q204)
                                 have q238 := @RankCircuits.Cash.L.unpackD ℝ q5 q209 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q237)
                                 have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q128) rfl
                                 have q240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q173) rfl
                                 have q241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q207) rfl
                                 let q242 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q173
                                 let q243 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q207
                                 have q244 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q240 q241 (@RankCircuits.Cash.Proof.aj ℝ q5 q242 q243)
                                 let q245 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q128
                                 have q246 := @RankCircuits.Cash.Proof.aj ℝ q5 q245 (RankCircuits.Cash.Proof.node q242 q243)
                                 have q247 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q239 q244 q246
                                 have q249 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl
                                 have q250 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q15 rfl
                                 have q251 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                 have q252 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
                                 have q253 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q15 rfl
                                 have q254 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                 have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q15 rfl
                                 have q256 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q257 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q58 q58 q19 q19 q255 q256
                                 have q258 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q257 q58 q252 q19 q253 q254
                                 have q259 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q258 q258 q249 q249 q250 q251
                                 have q260 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl
                                 have q261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q15 rfl
                                 have q262 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q259 q81 q260 q82 q261 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                 have q263 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999⟩) rfl
                                 have q264 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
                                 have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                 have q266 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                 have q267 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q268 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q267 q266 q38
                                 have q269 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q57 q262 q263 q264 q265 q268
                                 have q270 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                 have q271 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q206 (RankCircuits.Cash.Proof.leaf
                                   ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q206 q270 (@RankCircuits.Cash.Proof.azl ℝ q5 q206)
                                 have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q15 rfl
                                 have q273 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q274 := RankCircuits.Cash.L.posScaleD _ _ _ _ q263 q272 q273
                                 have q275 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                 have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q15 rfl
                                 have q277 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 1000000) q276
                                 have q278 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q277 q272
                                 have q279 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 1000000) q278
                                 have q280 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q281 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q280
                                 have q282 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q205)
                                 have q283 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q279 q281 q282
                                 have q284 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q283 (And.right (ssmall e))
                                 have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q205) rfl
                                 have q286 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q265 q285 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                 have q287 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q264 q286 (RankCircuits.Cash.L.packD _ _ q284)
                                 have q288 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q205 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                 have q289 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q36 q288 q38
                                 have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q15 rfl
                                 have q291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q205) rfl
                                 have q292 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q206
                                 have q293 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q290 q291 q292
                                 have q294 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q263 q293 (RankCircuits.Cash.L.negD _ _ _ q289 q287)
                                 have q295 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                 have q296 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q297 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q296 q295 q38
                                 have q298 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q297 (@RankCircuits.Cash.Proof.azl ℝ q5 q208)
                                 have q300 := fun (q248 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q208) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q210 q269 q271 q298 1 _ _ _
                                   (RankCircuits.Cash.L.packD _ _ q223) q274 q294 q248 (@Eq.refl Bool true)
                                 have q301 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q297 q233 q38
                                 have q302 := RankCircuits.Cash.L.negD _ _ _ q301 (RankCircuits.Cash.L.refute _ _ q300)
                                 have q303 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q207)) RankCircuits.Cash.Proof.Kind.ge q302
                                 have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q207) rfl
                                 have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨40, 0, 0⟩) (⟨0, 240, 0⟩) q70 rfl
                                 have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) q91 rfl
                                 have q307 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q308 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q306 q305 q307
                                 have q309 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ q207)
                                 have q310 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q308 q304 q309
                                 have q311 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q303 q97 q310
                                 have q312 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q207 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q313 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q207 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q314 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q125)
                                 have q315 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q313 q314
                                 have q316 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q210 q122 q220 q312 q315
                                 have q317 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q318 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q207) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q125) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q207)
                                   (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q125) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q313 q317 q38
                                 have q319 := RankCircuits.Cash.L.negD _ _ 4 q318 (RankCircuits.Cash.L.packD _ _ q316)
                                 have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q207) rfl
                                 have q321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q125) rfl
                                 let q322 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q125
                                 have q323 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q320 q321 (@RankCircuits.Cash.Proof.aj ℝ q5 q208 q322)
                                 have q324 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q14 q323 q319
                                 have q325 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q208 q322) RankCircuits.Cash.Proof.Kind.eq q324
                                 have q326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q207) rfl
                                 have q327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q125) rfl
                                 let q328 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q125
                                 have q329 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q207) q328
                                 have q330 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q326 q327 q329
                                 have q331 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q207 (⟨0, 40, 0⟩) (⟨32, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                 let q332 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q207
                                 have q333 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q331 (@RankCircuits.Cash.Proof.aj ℝ q5 q332 q328)
                                 have q334 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node q332 q328)
                                 have q335 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q333 q334
                                 have q336 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q311 (RankCircuits.Cash.Proof.heqMul _ _ _ q325 q330) q335
                                 have q337 := @RankCircuits.Cash.Proof.aj ℝ q5 q245 (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 let q338 := RankCircuits.Cash.Proof.node q245 (RankCircuits.Cash.Proof.leaf ⟨0, 240, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q339 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q338
                                 have q340 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q337 q339
                                 have q341 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q207 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                 have q342 := @RankCircuits.Cash.Proof.right0 ℝ _ q332 q328 q243 RankCircuits.Cash.Proof.z q328 q341 (@RankCircuits.Cash.Proof.azl ℝ q5 q328)
                                 have q343 := @RankCircuits.Cash.Proof.left1 ℝ _ q242 q243 (RankCircuits.Cash.Proof.node q332 q328) q328 (RankCircuits.Cash.Proof.node q242 q328) q342 (@RankCircuits.Cash.Proof.aj ℝ q5 q242 q328)
                                 let q344 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q338
                                 have q345 := @RankCircuits.Cash.Proof.aj ℝ q5 q344 (RankCircuits.Cash.Proof.node q242 q328)
                                 have q346 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q340 q343 q345
                                 have q347 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q238 q247) q336 q346
                                 have q348 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q173 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                 have q349 := @RankCircuits.Cash.Proof.right0 ℝ _ q242 q328 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q173) RankCircuits.Cash.Proof.z q328 q348 (@RankCircuits.Cash.Proof.azl ℝ q5 q328)
                                 have q350 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q349 (@RankCircuits.Cash.Proof.aj ℝ q5 q112 q328)
                                 have q351 := @RankCircuits.Cash.Proof.aj ℝ q5 q344 (RankCircuits.Cash.Proof.node q112 q328)
                                 have q352 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q350 q351
                                 have q353 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q203 q347 q352
                                 have q354 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
                                 have q355 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q128 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                 have q356 := @RankCircuits.Cash.Proof.left1 ℝ _ q119 q135 q245 RankCircuits.Cash.Proof.z q119 q355 (@RankCircuits.Cash.Proof.azr ℝ q5 q119)
                                 have q357 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨239, 0, 0⟩) (⟨0, 240, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q358 := @RankCircuits.Cash.Proof.aj ℝ q5 q119 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q359 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q356 q357 q358
                                 let q360 := RankCircuits.Cash.Proof.node q119 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q361 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q354 q359 (@RankCircuits.Cash.Proof.azl ℝ q5 q360)
                                 have q362 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q109 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have q363 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q125 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                 have q364 := @RankCircuits.Cash.Proof.both ℝ _ q113 q136 q112 q328 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q362 q363 q38
                                 have q365 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q164) (RankCircuits.Cash.Proof.node q113 q136) q344
                                   (RankCircuits.Cash.Proof.node q112 q328) q360 RankCircuits.Cash.Proof.z q360 q361 q364 (@RankCircuits.Cash.Proof.azr ℝ q5 q360)
                                 have q366 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q169 q353 q365
                                 have q368 := fun (q1 : (¬1 / 2 ≤ 1 - q3 ^ 40 :)) => have q44 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q43 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                   have q46 := (RankCircuits.Cash.L.negD _ _ 1 q45 (RankCircuits.Cash.L.packD _ _ q44) :); have q50 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q19 q49 q46 :);
                                   have q56 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q14 q55 (RankCircuits.Cash.L.negD _ _ _ q52 q50) :); have q64 := (fun (q4 : RankCircuits.Cash.L.D q10 6) =>
                                   RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q11 q60 q13 q62 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q5 q7) q18 q56 q4 (@Eq.refl Bool true) :);
                                   have q65 := (@RankCircuits.Cash.L.unpackD ℝ q5 q10 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q64) :);
                                   have q367 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q65 q366 (@RankCircuits.Cash.Proof.both ℝ _ q9 _ q119 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q8 _ _
                                   (@Eq.refl Bool true)) q61 q38) :); (RankCircuits.Cash.Proof.hfalse q367 :)
                                 exact Classical.byContradiction q368)
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q9 := fun (q1 : ¬e.eps / 2 ≤ t e * side T i) => have q3 : (0 : ℝ) < e.eps := ((Dial.eps_pos e) :); have q4 : (e.eps : ℝ) ≤ (T.w i) := ((And.left (@range e Z T i)) :);
       have q5 : ((t e * side T i) : ℝ) < (e.eps / 2) := ((not_le.mp q1) :); have q6 : (e.eps : ℝ) ≤ (T.w i) := ((And.left (@range e Z T i)) :); have q7 : (((1 - e.s ^ 40) * T.w i :) : ℝ) ≤ (t e * side T i) := ((@side_lower e Z T i) :);
       (lt_irrefl _ (by linear_combination 2 * (mul_nonneg (sub_nonneg.mpr this) (le_of_lt (add_pos_of_pos_of_nonneg (sub_pos.mpr q3) (sub_nonneg.mpr q4)))) + 2 * q5 + q6 + 2 * q7 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q9)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := e.eps
   let q3 := side T i
   let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q6 := e.s
   let q7 := q6⁻¹
   let q8 := RankCircuits.Cash.Proof.pre q7 100 RankCircuits.Cash.Proof.eps
   let q9 := RankCircuits.Cash.Proof.pre q3 1 q8
   let q10 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q11 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q10) 1 RankCircuits.Cash.Proof.eps
   let q12 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   let q13 := RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps
   let q14 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q13)) 1 RankCircuits.Cash.Proof.eps
   let q15 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   let q16 := RankCircuits.Cash.Proof.node q12 q15
   have q17 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q10
   have q18 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
   have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q13) rfl
   have q20 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (And.right (eps_small e)))
   have q21 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q18 q19 (RankCircuits.Cash.L.packD _ _ q20)
   have q22 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
   have q23 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
   have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q23) rfl
   have q25 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q7 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q7)) q24
   have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 q23) rfl
   have q27 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q25 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q26
   have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 3 q23) rfl
   have q29 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q27 q28
   have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 6 q23) rfl
   have q31 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q29 q30
   have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 12 12 q23) rfl
   have q33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q31 q32
   have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 24 1 q23) rfl
   have q35 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q33 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q34
   have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 25 25 q23) rfl
   have q37 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q35 q36
   have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 50 50 q23) rfl
   have q39 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q37 q38
   have q40 := RankCircuits.Cash.Proof.preR q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q8)
   have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
   let q42 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   let q43 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   have q45 := @RankCircuits.Cash.Proof.normMul ℝ _ (q7 ^ 100 :) q3 q42 q44 q10 q39 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q41
   have q46 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q47 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 q2 2) (@RankCircuits.Cash.Proof.normMul ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) (@RankCircuits.Cash.Proof.invConst ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normNat ℝ _ 2) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q23 rfl)) q19)
   have q48 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q13 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q49 := RankCircuits.Cash.Proof.normSub (t e * q3) _ _ _ _ q45 (RankCircuits.Cash.Proof.normNeg _ _ _ q47 q48) (@RankCircuits.Cash.Proof.ajs ℝ _ q10 _)
   have q50 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q49 a
   have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q13 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q53 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
   have q54 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q13) q10 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q13) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q9) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q51 q52 q53
   have q55 := RankCircuits.Cash.L.negD _ _ 5 q54 (RankCircuits.Cash.L.packD _ _ q50)
   have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q13) rfl
   have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) (@Eq.refl Bool true)
   let q58 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   have q59 := @RankCircuits.Cash.Proof.aj ℝ q5 q58 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q9)
   have q60 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q56 q57 q59
   have q61 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q22 q60 q55
   have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q64 := @RankCircuits.Cash.Proof.both ℝ _ q58 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q9) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ q9) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q62 q63 q53
   have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q13) rfl
   have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
   have q67 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q13) q10
   have q68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q65 q66 q67
   have q69 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q18 q68 (RankCircuits.Cash.L.negD _ _ _ q64 q61)
   have q71 := fun (q4 : RankCircuits.Cash.L.D q16 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q17 (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q10 _ _ q10
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q13 _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ q10)) (@RankCircuits.Cash.Proof.left1 ℝ _ q12 q15 _ _ q12 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q14 _ _ rfl)
     (@RankCircuits.Cash.Proof.azr ℝ _ q12)) _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q5 q10) q21 q69 q4 rfl
   have q72 := @RankCircuits.Cash.L.unpackD ℝ q5 q16 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q71)
   have q73 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
   have q74 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q76 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
   have q77 := RankCircuits.Cash.L.log2Upper _ _ q74 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q75 q76)
   have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q23 rfl
   have q79 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q79 rfl
   have q81 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q78 q80 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q82 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q73 q81 (RankCircuits.Cash.L.packD _ _ q77)
   have q83 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q82
   have q84 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨854923846156217828325112503, 0, 892849999999⟩) rfl
   have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨854923846156217828325112503, 0, 892849999999⟩) (⟨854923846156217828325112503, 0, 892849999999⟩) q23 rfl
   have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨854923846156217828325112503, 0, 892849999999⟩) (⟨0, 24667887527790968274, 17856⟩) q79 rfl
   have q87 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q85 q86 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q88 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q83 q84 q87
   let q89 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 6 RankCircuits.Cash.Proof.eps)
   have q90 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q89
   let q91 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 12 RankCircuits.Cash.Proof.eps)
   have q92 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q91
   let q93 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q89) 1 RankCircuits.Cash.Proof.eps
   have q94 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q93 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q95 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q93 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q96 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q91) 1 RankCircuits.Cash.Proof.eps
   let q97 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q96
   have q98 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q95 (@RankCircuits.Cash.Proof.azr ℝ q5 q97)
   have q99 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q90 q92 q30 q94 q98
   have q100 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q99)
   have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q96) (@Eq.refl Bool true)
   have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q93) (@Eq.refl Bool true)
   let q103 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q96
   let q104 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q93
   have q105 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q101 q102 (@RankCircuits.Cash.Proof.aj ℝ q5 q103 q104)
   have q106 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q88 (RankCircuits.Cash.Proof.heqMul _ _ _ q100 q105) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q103 q104 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q103) (@RankCircuits.Cash.Proof.aj ℝ _ _ q104)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q107 := RankCircuits.Cash.Proof.preB q6 _ _ _ 250000 250000 q23
   have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 rfl
   let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 250000 RankCircuits.Cash.Proof.eps)
   have q110 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q109
   let q111 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 500000 RankCircuits.Cash.Proof.eps)
   have q112 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q111
   let q113 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q109) 1 RankCircuits.Cash.Proof.eps
   have q114 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q113 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q113 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q116 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q111) 1 RankCircuits.Cash.Proof.eps
   let q117 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q116
   have q118 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q115 (@RankCircuits.Cash.Proof.azr ℝ q5 q117)
   have q119 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q110 q112 q108 q114 q118
   have q120 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q119)
   have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q116) (@Eq.refl Bool true)
   have q122 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q113) (@Eq.refl Bool true)
   let q123 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q116
   let q124 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q113
   have q125 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q121 q122 (@RankCircuits.Cash.Proof.aj ℝ q5 q123 q124)
   let q127 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 7 RankCircuits.Cash.Proof.eps)
   let q128 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q127) 1 RankCircuits.Cash.Proof.eps
   let q129 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q128
   let q130 := RankCircuits.Cash.Proof.pre (Real.log q6) 1 RankCircuits.Cash.Proof.eps
   let q131 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q130
   let q132 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 6 RankCircuits.Cash.Proof.eps)
   let q133 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q132) 1 RankCircuits.Cash.Proof.eps
   let q134 := RankCircuits.Cash.Proof.node q129 (RankCircuits.Cash.Proof.node q131 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q133))
   have q135 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q132
   have q136 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q127
   have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 6 1 q23) rfl
   have q138 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q6)
   have q139 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q138
   let q140 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q133
   let q141 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q130
   have q142 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q133 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q144 := @RankCircuits.Cash.Proof.both ℝ _ q131 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q133) q141 q140 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q142 q143 q53
   have q145 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q144 (@RankCircuits.Cash.Proof.azr ℝ q5 q129)
   have q146 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q135 q139 q136 q137 (@RankCircuits.Cash.Proof.ajs ℝ q5 q140 q141) q145
   have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 3 3 q23) rfl
   let q151 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 3 RankCircuits.Cash.Proof.eps)
   have q152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 2 1 q23) rfl
   let q154 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 2 RankCircuits.Cash.Proof.eps)
   have q155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1 1 q23) rfl
   have q156 := And.right (And.right (And.right (And.right (eps_small e))))
   have q157 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
     (@RankCircuits.Cash.Proof.normZero ℝ _) q53) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q156
   have q159 := fun (q153 : RankCircuits.Cash.L.D q154 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q155 1 1 _ (RankCircuits.Cash.L.packD _ _ q157) (RankCircuits.Cash.L.packD _ _ q157) q153 rfl
   have q161 := fun (q150 : RankCircuits.Cash.L.D q151 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q152 _ 1 _ (RankCircuits.Cash.L.refute _ _ q159) (RankCircuits.Cash.L.packD _ _ q157) q150 rfl
   have q163 := fun (q148 : RankCircuits.Cash.L.D q132 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q149 _ _ _ (RankCircuits.Cash.L.refute _ _ q161) (RankCircuits.Cash.L.refute _ _ q161) q148 rfl
   have q165 := fun (q147 : RankCircuits.Cash.L.D q127 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q137 _ 1 _ (RankCircuits.Cash.L.refute _ _ q163) (RankCircuits.Cash.L.packD _ _ q157) q147 rfl
   have q166 := @RankCircuits.Cash.L.weaken ℝ _ q127 1 3 rfl (RankCircuits.Cash.L.refute _ _ q165)
   have q168 := fun (q126 : RankCircuits.Cash.L.D q134 3) => RankCircuits.Cash.L.orClash _ _ _ _ q146 q166 q126
   have q169 := @RankCircuits.Cash.L.unpackD ℝ q5 q134 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q168)
   have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 131072, 0⟩) (⟨0, 131072, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q128) (@Eq.refl Bool true)
   have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 131072, 0⟩) (⟨131072, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   have q172 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 131072, 0⟩) (⟨131072, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q133) (@Eq.refl Bool true)
   let q173 := RankCircuits.Cash.Proof.leaf ⟨131072, 0, 0⟩ q130
   let q174 := RankCircuits.Cash.Proof.leaf ⟨131072, 0, 0⟩ q133
   have q175 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q171 q172 (@RankCircuits.Cash.Proof.aj ℝ q5 q173 q174)
   let q176 := RankCircuits.Cash.Proof.leaf ⟨0, 131072, 0⟩ q128
   have q177 := @RankCircuits.Cash.Proof.aj ℝ q5 q176 (RankCircuits.Cash.Proof.node q173 q174)
   have q178 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q175 q177
   have q179 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q120 q125) (RankCircuits.Cash.Proof.heqMul _ _ _ q169 q178) (@RankCircuits.Cash.Proof.left0 ℝ _ q123 q124 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ q176 _ q123 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q123 q176) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q124))
   have q180 := RankCircuits.Cash.Proof.preB q6 _ _ _ 1953 1953 q23
   have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q180 rfl
   let q182 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 1953 RankCircuits.Cash.Proof.eps)
   have q183 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q182
   let q184 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 3906 RankCircuits.Cash.Proof.eps)
   have q185 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q184
   let q186 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q182) 1 RankCircuits.Cash.Proof.eps
   have q187 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q186 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q188 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q186 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q189 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q184) 1 RankCircuits.Cash.Proof.eps
   let q190 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q189
   have q191 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q188 (@RankCircuits.Cash.Proof.azr ℝ q5 q190)
   have q192 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q183 q185 q181 q187 q191
   have q193 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q192)
   have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q189) (@Eq.refl Bool true)
   have q195 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 256, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q186) (@Eq.refl Bool true)
   let q196 := RankCircuits.Cash.Proof.leaf ⟨0, 256, 0⟩ q189
   let q197 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q186
   have q198 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q194 q195 (@RankCircuits.Cash.Proof.aj ℝ q5 q196 q197)
   let q199 := RankCircuits.Cash.Proof.node q123 q176
   let q200 := RankCircuits.Cash.Proof.node q197 q174
   have q201 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q174 q197) (@RankCircuits.Cash.Proof.aj ℝ q5 q173 q200)
   let q202 := RankCircuits.Cash.Proof.node q199 q196
   let q203 := RankCircuits.Cash.Proof.node q173 q200
   have q204 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q199 q196) q201 (@RankCircuits.Cash.Proof.aj ℝ q5 q202 q203)
   have q205 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q202 q203) q124
   have q206 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q204 q205
   have q207 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q179 (RankCircuits.Cash.Proof.heqMul _ _ _ q193 q198) q206
   let q209 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 3 RankCircuits.Cash.Proof.eps)
   let q210 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q209) 1 RankCircuits.Cash.Proof.eps
   let q211 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q210
   let q212 := RankCircuits.Cash.Proof.pre (Real.log q7) 1 RankCircuits.Cash.Proof.eps
   let q213 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q212
   let q214 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 2 RankCircuits.Cash.Proof.eps)
   let q215 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q214) 1 RankCircuits.Cash.Proof.eps
   let q216 := RankCircuits.Cash.Proof.node q211 (RankCircuits.Cash.Proof.node q213 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q215))
   have q217 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q214
   have q218 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q209
   have q219 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q7)
   have q220 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q219
   let q221 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q215
   let q222 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q212
   have q223 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q212 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q224 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q225 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q223 q224 q53
   have q226 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q225 (@RankCircuits.Cash.Proof.azr ℝ q5 q211)
   have q227 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q217 q220 q218 q26 (@RankCircuits.Cash.Proof.ajs ℝ q5 q221 q222) q226
   have q231 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q6)
   let q237 := RankCircuits.Cash.Proof.pre q6 1 RankCircuits.Cash.Proof.eps
   have q238 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q237 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q239 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q238
   have q240 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q237)
   have q241 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q239 q240
   have q244 := fun (q236 : q6 ≤ 0) => have q242 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q241 q236 :); have q243 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q242)
     (@RankCircuits.Cash.L.negD ℝ _ _ _ 1 q238 (RankCircuits.Cash.L.packD _ _ q157)) :); (RankCircuits.Cash.L.botD _ q243 :)
   have q245 := fun (q230 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps)) 6) => have q235 := (fun (q232 : 0 < q6⁻¹) =>
     have q233 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.invOther ℝ _ q6 q6 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6)
     (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q53) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q232 :);
     have q234 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q233) q230 :); (RankCircuits.Cash.L.botD _ q234 :) :); (Or.elim (And.left (And.right q231)) q235 q244 :)
   have q247 := fun (q229 : RankCircuits.Cash.L.D q214 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _ (RankCircuits.Cash.L.refute _ _ q245) (RankCircuits.Cash.L.refute _ _ q245) q229 rfl
   have q249 := fun (q228 : RankCircuits.Cash.L.D q209 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q247) (RankCircuits.Cash.L.refute _ _ q245) q228 rfl
   have q250 := @RankCircuits.Cash.L.weaken ℝ _ q209 1 3 rfl (RankCircuits.Cash.L.refute _ _ q249)
   have q252 := fun (q208 : RankCircuits.Cash.L.D q216 3) => RankCircuits.Cash.L.orClash _ _ _ _ q227 q250 q208
   have q253 := @RankCircuits.Cash.L.unpackD ℝ q5 q216 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q252)
   have q254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q210) (@Eq.refl Bool true)
   have q255 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q212) rfl
   have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q215) rfl
   have q257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q255 q256 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q258 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q210
   let q259 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q215
   have q260 := @RankCircuits.Cash.Proof.aj ℝ q5 q258 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q212) q259)
   have q261 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q254 q257 q260
   have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 61 61 q23) rfl
   let q263 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 61 RankCircuits.Cash.Proof.eps)
   have q264 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q263
   let q265 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 122 RankCircuits.Cash.Proof.eps)
   have q266 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q265
   let q267 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q263) 1 RankCircuits.Cash.Proof.eps
   have q268 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q267 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q269 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q267 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q270 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q265) 1 RankCircuits.Cash.Proof.eps
   let q271 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q270
   have q272 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q269 (@RankCircuits.Cash.Proof.azr ℝ q5 q271)
   have q273 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q264 q266 q262 q268 q272
   have q274 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q273)
   have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8192, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q270) (@Eq.refl Bool true)
   have q276 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8192, 0⟩) (⟨16384, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q267) (@Eq.refl Bool true)
   let q277 := RankCircuits.Cash.Proof.leaf ⟨0, 8192, 0⟩ q270
   have q278 := @RankCircuits.Cash.Proof.aj ℝ q5 q277 (RankCircuits.Cash.Proof.leaf ⟨16384, 0, 0⟩ q267)
   have q279 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q275 q276 q278
   let q281 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q267
   let q282 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 60 RankCircuits.Cash.Proof.eps)
   let q283 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q282) 1 RankCircuits.Cash.Proof.eps
   let q284 := RankCircuits.Cash.Proof.node q281 (RankCircuits.Cash.Proof.node q131 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q283))
   have q285 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q282
   have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 60 1 q23) rfl
   let q287 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q283
   have q288 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q283 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q289 := @RankCircuits.Cash.Proof.both ℝ _ q131 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q283) q141 q287 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q142 q288 q53
   have q290 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q289 (@RankCircuits.Cash.Proof.azr ℝ q5 q281)
   have q291 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q285 q139 q264 q286 (@RankCircuits.Cash.Proof.ajs ℝ q5 q287 q141) q290
   have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 30 30 q23) rfl
   let q296 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 30 RankCircuits.Cash.Proof.eps)
   have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 15 15 q23) rfl
   let q299 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 15 RankCircuits.Cash.Proof.eps)
   have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 14 1 q23) rfl
   let q302 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 14 RankCircuits.Cash.Proof.eps)
   have q303 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 7 7 q23) rfl
   have q305 := fun (q301 : RankCircuits.Cash.L.D q302 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q303 _ _ _ (RankCircuits.Cash.L.refute _ _ q165) (RankCircuits.Cash.L.refute _ _ q165) q301 rfl
   have q307 := fun (q298 : RankCircuits.Cash.L.D q299 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q300 _ 1 _ (RankCircuits.Cash.L.refute _ _ q305) (RankCircuits.Cash.L.packD _ _ q157) q298 rfl
   have q309 := fun (q295 : RankCircuits.Cash.L.D q296 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q297 _ _ _ (RankCircuits.Cash.L.refute _ _ q307) (RankCircuits.Cash.L.refute _ _ q307) q295 rfl
   have q311 := fun (q293 : RankCircuits.Cash.L.D q282 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q294 _ _ _ (RankCircuits.Cash.L.refute _ _ q309) (RankCircuits.Cash.L.refute _ _ q309) q293 rfl
   have q313 := fun (q292 : RankCircuits.Cash.L.D q263 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q286 _ 1 _ (RankCircuits.Cash.L.refute _ _ q311) (RankCircuits.Cash.L.packD _ _ q157) q292 rfl
   have q314 := @RankCircuits.Cash.L.weaken ℝ _ q263 1 3 rfl (RankCircuits.Cash.L.refute _ _ q313)
   have q316 := fun (q280 : RankCircuits.Cash.L.D q284 3) => RankCircuits.Cash.L.orClash _ _ _ _ q291 q314 q280
   have q317 := @RankCircuits.Cash.L.unpackD ℝ q5 q284 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q316)
   have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16384, 0⟩) (⟨0, 16384, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q267) rfl
   have q319 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16384, 0⟩) (⟨16384, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16384, 0⟩) (⟨16384, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q283) (@Eq.refl Bool true)
   let q321 := RankCircuits.Cash.Proof.leaf ⟨16384, 0, 0⟩ q130
   let q322 := RankCircuits.Cash.Proof.leaf ⟨16384, 0, 0⟩ q283
   have q323 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q319 q320 (@RankCircuits.Cash.Proof.aj ℝ q5 q321 q322)
   let q324 := RankCircuits.Cash.Proof.node q321 q322
   have q325 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 16384, 0⟩ q267) q324
   have q326 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q318 q323 q325
   have q327 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q274 q279) (RankCircuits.Cash.Proof.heqMul _ _ _ q317 q326) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q324 _ q277 _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q277 _ _ _ q277 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q267 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q277)) (@RankCircuits.Cash.Proof.aj ℝ _ q277 q324))
   let q329 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 25 RankCircuits.Cash.Proof.eps)
   let q330 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q329) 1 RankCircuits.Cash.Proof.eps
   let q331 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q330
   let q332 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 24 RankCircuits.Cash.Proof.eps)
   let q333 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q332) 1 RankCircuits.Cash.Proof.eps
   let q334 := RankCircuits.Cash.Proof.node q331 (RankCircuits.Cash.Proof.node q213 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q333))
   have q335 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q332
   have q336 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q329
   let q337 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q333
   have q338 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q333 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q339 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q223 q338 q53
   have q340 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q339 (@RankCircuits.Cash.Proof.azr ℝ q5 q331)
   have q341 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q335 q220 q336 q34 (@RankCircuits.Cash.Proof.ajs ℝ q5 q337 q222) q340
   have q347 := fun (q345 : RankCircuits.Cash.L.D q89 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q249) (RankCircuits.Cash.L.refute _ _ q249) q345 rfl
   have q349 := fun (q344 : RankCircuits.Cash.L.D q91 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _ (RankCircuits.Cash.L.refute _ _ q347) (RankCircuits.Cash.L.refute _ _ q347) q344 rfl
   have q351 := fun (q343 : RankCircuits.Cash.L.D q332 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q349) (RankCircuits.Cash.L.refute _ _ q349) q343 rfl
   have q353 := fun (q342 : RankCircuits.Cash.L.D q329 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q351) (RankCircuits.Cash.L.refute _ _ q245) q342 rfl
   have q354 := @RankCircuits.Cash.L.weaken ℝ _ q329 1 3 rfl (RankCircuits.Cash.L.refute _ _ q353)
   have q356 := fun (q328 : RankCircuits.Cash.L.D q334 3) => RankCircuits.Cash.L.orClash _ _ _ _ q341 q354 q328
   have q357 := @RankCircuits.Cash.L.unpackD ℝ q5 q334 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q356)
   have q358 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q330) (@Eq.refl Bool true)
   have q359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q212) rfl
   have q360 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q333) rfl
   have q361 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q359 q360 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q362 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q330
   let q363 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q333
   have q364 := @RankCircuits.Cash.Proof.aj ℝ q5 q362 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q212) q363)
   have q365 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q358 q361 q364
   have q366 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q327 (RankCircuits.Cash.Proof.heqMul _ _ _ q357 q365) (@RankCircuits.Cash.Proof.right0 ℝ _ q362 _ _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q277 q324 q362 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q277 q362) (@RankCircuits.Cash.Proof.aj ℝ _ _ q324)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q367 := RankCircuits.Cash.Proof.node q277 q362
   let q368 := RankCircuits.Cash.Proof.node q258 q367
   have q369 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q258 q367) (@RankCircuits.Cash.Proof.aj ℝ q5 q368 q324)
   have q370 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q212 (⟨32, 0, 0⟩) (⟨4, 0, 0⟩) (⟨36, 0, 0⟩) rfl
   let q371 := RankCircuits.Cash.Proof.leaf ⟨36, 0, 0⟩ q212
   let q372 := RankCircuits.Cash.Proof.node q363 q259
   have q373 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q370 (@RankCircuits.Cash.Proof.ajs ℝ q5 q259 q363) (@RankCircuits.Cash.Proof.aj ℝ q5 q371 q372)
   let q374 := RankCircuits.Cash.Proof.node q371 q372
   have q375 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q368 q324) q374
   have q376 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q369 q373 q375
   have q377 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q253 q261) q366 q376
   have q378 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q130 (⟨131072, 0, 0⟩) (⟨16384, 0, 0⟩) (⟨147456, 0, 0⟩) rfl
   let q379 := RankCircuits.Cash.Proof.node q322 q174
   have q380 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q174 q322) (@RankCircuits.Cash.Proof.aj ℝ q5 q197 q379)
   let q381 := RankCircuits.Cash.Proof.leaf ⟨147456, 0, 0⟩ q130
   let q382 := RankCircuits.Cash.Proof.node q197 q379
   have q383 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q378 q380 (@RankCircuits.Cash.Proof.aj ℝ q5 q381 q382)
   let q384 := RankCircuits.Cash.Proof.node q202 q368
   let q385 := RankCircuits.Cash.Proof.node q381 q382
   have q386 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q202 q368) q383 (@RankCircuits.Cash.Proof.aj ℝ q5 q384 q385)
   have q387 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q384 q385) (RankCircuits.Cash.Proof.node q124 q374)
   have q388 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q386 (@RankCircuits.Cash.Proof.aj ℝ q5 q124 q374) q387
   have q389 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q207 q377 q388
   let q390 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨854923846156217828325112503, 0, 892849999999⟩ RankCircuits.Cash.Proof.eps) q103
   let q391 := RankCircuits.Cash.Proof.node q381 q104
   have q392 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q104 q381) (@RankCircuits.Cash.Proof.aj ℝ q5 q391 q382)
   let q393 := RankCircuits.Cash.Proof.node q390 q384
   let q394 := RankCircuits.Cash.Proof.node q391 q382
   have q395 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q390 q384) q392 (@RankCircuits.Cash.Proof.aj ℝ q5 q393 q394)
   have q396 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 24667887527790968274, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q374
   let q397 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 24667887527790968274, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q374
   have q398 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q396 (@RankCircuits.Cash.Proof.aj ℝ q5 q124 q397)
   have q399 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q393 q394) (RankCircuits.Cash.Proof.node q124 q397)
   have q400 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q395 q398 q399
   have q401 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q106 q389 q400
   let q403 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 15625 RankCircuits.Cash.Proof.eps)
   let q404 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q403) 1 RankCircuits.Cash.Proof.eps
   let q405 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q404
   let q406 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 15624 RankCircuits.Cash.Proof.eps)
   let q407 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q406) 1 RankCircuits.Cash.Proof.eps
   let q408 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q405 q131) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q407)
   have q409 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q406
   have q410 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q403
   have q411 := RankCircuits.Cash.Proof.preB q6 _ _ _ 15624 1 q23
   have q412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q411 rfl
   let q413 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q407
   have q414 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q142 (@RankCircuits.Cash.Proof.azr ℝ q5 q405)
   have q415 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q407 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q416 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q414 q415 (@RankCircuits.Cash.Proof.azr ℝ q5 q405)
   have q417 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q409 q139 q410 q412 (@RankCircuits.Cash.Proof.ajs ℝ q5 q413 q141) q416
   have q420 := RankCircuits.Cash.Proof.preB q6 _ _ _ 7812 7812 q23
   have q421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q420 rfl
   let q423 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 7812 RankCircuits.Cash.Proof.eps)
   have q424 := RankCircuits.Cash.Proof.preB q6 _ _ _ 3906 3906 q23
   have q425 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q424 rfl
   have q428 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q6 _ _ _ 1952 1 q23) rfl
   let q430 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 1952 RankCircuits.Cash.Proof.eps)
   have q431 := RankCircuits.Cash.Proof.preB q6 _ _ _ 976 976 q23
   have q432 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q431 rfl
   let q434 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 976 RankCircuits.Cash.Proof.eps)
   have q435 := RankCircuits.Cash.Proof.preB q6 _ _ _ 488 488 q23
   have q436 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q435 rfl
   let q438 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 488 RankCircuits.Cash.Proof.eps)
   have q439 := RankCircuits.Cash.Proof.preB q6 _ _ _ 244 244 q23
   have q440 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q439 rfl
   let q442 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 244 RankCircuits.Cash.Proof.eps)
   have q443 := RankCircuits.Cash.Proof.preB q6 _ _ _ 122 122 q23
   have q444 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q443 rfl
   have q447 := fun (q445 : RankCircuits.Cash.L.D q265 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q262 _ _ _ (RankCircuits.Cash.L.refute _ _ q313) (RankCircuits.Cash.L.refute _ _ q313) q445 rfl
   have q449 := fun (q441 : RankCircuits.Cash.L.D q442 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q444 _ _ _ (RankCircuits.Cash.L.refute _ _ q447) (RankCircuits.Cash.L.refute _ _ q447) q441 rfl
   have q451 := fun (q437 : RankCircuits.Cash.L.D q438 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q440 _ _ _ (RankCircuits.Cash.L.refute _ _ q449) (RankCircuits.Cash.L.refute _ _ q449) q437 rfl
   have q453 := fun (q433 : RankCircuits.Cash.L.D q434 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q436 _ _ _ (RankCircuits.Cash.L.refute _ _ q451) (RankCircuits.Cash.L.refute _ _ q451) q433 rfl
   have q455 := fun (q429 : RankCircuits.Cash.L.D q430 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q432 _ _ _ (RankCircuits.Cash.L.refute _ _ q453) (RankCircuits.Cash.L.refute _ _ q453) q429 rfl
   have q457 := fun (q427 : RankCircuits.Cash.L.D q182 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q428 _ 1 _ (RankCircuits.Cash.L.refute _ _ q455) (RankCircuits.Cash.L.packD _ _ q157) q427 rfl
   have q459 := fun (q426 : RankCircuits.Cash.L.D q184 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q181 _ _ _ (RankCircuits.Cash.L.refute _ _ q457) (RankCircuits.Cash.L.refute _ _ q457) q426 rfl
   have q461 := fun (q422 : RankCircuits.Cash.L.D q423 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q425 _ _ _ (RankCircuits.Cash.L.refute _ _ q459) (RankCircuits.Cash.L.refute _ _ q459) q422 rfl
   have q463 := fun (q419 : RankCircuits.Cash.L.D q406 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q421 _ _ _ (RankCircuits.Cash.L.refute _ _ q461) (RankCircuits.Cash.L.refute _ _ q461) q419 rfl
   have q465 := fun (q418 : RankCircuits.Cash.L.D q403 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q412 _ 1 _ (RankCircuits.Cash.L.refute _ _ q463) (RankCircuits.Cash.L.packD _ _ q157) q418 rfl
   have q466 := @RankCircuits.Cash.L.weaken ℝ _ q403 1 3 rfl (RankCircuits.Cash.L.refute _ _ q465)
   have q468 := fun (q402 : RankCircuits.Cash.L.D q408 3) => RankCircuits.Cash.L.orClash _ _ _ _ q417 q466 q402
   have q469 := @RankCircuits.Cash.L.unpackD ℝ q5 q408 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q468)
   have q470 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q407) rfl
   have q471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q404) (@Eq.refl Bool true)
   have q472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   let q473 := RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q404
   let q474 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q130
   have q475 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q471 q472 (@RankCircuits.Cash.Proof.aj ℝ q5 q473 q474)
   let q476 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q407
   have q477 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q473 q474) q476
   have q478 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q475 q470 q477
   let q480 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q58) 1 RankCircuits.Cash.Proof.eps
   let q481 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q480
   let q482 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 1000000 RankCircuits.Cash.Proof.eps)
   let q483 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q482) 1 RankCircuits.Cash.Proof.eps
   let q484 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q483
   have q485 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q482
   have q486 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q58
   have q487 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q6 2 q154 _ q151 (@RankCircuits.Cash.Proof.powDouble ℝ _ q6 1 _ q154 (@RankCircuits.Cash.Proof.normPowOne ℝ _ q6 _
     (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6)) q155) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q152) q149
   have q488 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q487 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q137
   have q489 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q488 q303
   have q490 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q489 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q300
   have q491 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q490 q297
   have q492 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q491 q294
   have q493 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q492 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q286
   have q494 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q493 q262
   have q495 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q494 q444
   have q496 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q495 q440
   have q497 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q496 q436
   have q498 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q497 q432
   have q499 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q498 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q428
   have q500 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q499 q181
   have q501 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q500 q425
   have q502 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q501 q421
   have q503 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q502 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q6) q412
   have q504 := RankCircuits.Cash.Proof.preB q6 _ _ _ 15625 15625 q23
   have q505 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q504 rfl
   have q506 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q503 q505
   have q507 := RankCircuits.Cash.Proof.preB q6 _ _ _ 31250 31250 q23
   have q508 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q507 rfl
   have q509 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q506 q508
   have q510 := RankCircuits.Cash.Proof.preB q6 _ _ _ 62500 62500 q23
   have q511 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q510 rfl
   have q512 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q509 q511
   have q513 := RankCircuits.Cash.Proof.preB q6 _ _ _ 125000 125000 q23
   have q514 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q513 rfl
   have q515 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q512 q514
   have q516 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q515 q108
   have q517 := RankCircuits.Cash.Proof.preB q6 _ _ _ 500000 500000 q23
   have q518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q517 rfl
   have q519 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q516 q518
   have q520 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q519 (@RankCircuits.Cash.Proof.normNeg ℝ _ q2 q58 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q2) q62) (@RankCircuits.Cash.Proof.aj ℝ _ q482 _)
   have q521 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q520 (And.left (eps_small e))
   have q522 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q523 := @RankCircuits.Cash.Proof.left1 ℝ _ q482 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13) q58 RankCircuits.Cash.Proof.z q482 q522 (@RankCircuits.Cash.Proof.azr ℝ q5 q482)
   have q524 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q480 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q525 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q483
   have q526 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q524 (@RankCircuits.Cash.Proof.azl ℝ q5 q525)
   have q527 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q480 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q528 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q483 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q529 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q527 q528 q53
   have q531 := fun (q479 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q481 q484) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q485 q486 q523 q526 _ 1 5 2 (@RankCircuits.Cash.L.topD ℝ q5 q482)
     (RankCircuits.Cash.L.packD _ _ q20) (RankCircuits.Cash.L.packD _ _ q521) (RankCircuits.Cash.L.negD _ _ _ q529 q479) (@Eq.refl Bool true)
   have q532 := RankCircuits.Cash.L.negD _ _ _ q529 (RankCircuits.Cash.L.refute _ _ q531)
   let q533 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q480
   have q534 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q533 q525) RankCircuits.Cash.Proof.Kind.ge q532
   have q535 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q469 q478) q534 (@RankCircuits.Cash.Proof.both ℝ _ _ q476 q533 q525 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q473 q474 q533 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q473 q533) (@RankCircuits.Cash.Proof.aj ℝ _ _ q474)) (@RankCircuits.Cash.Proof.ajs ℝ _ q476 q525) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q536 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q423
   have q537 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q189 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q538 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q189 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q539 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q423) 1 RankCircuits.Cash.Proof.eps
   let q540 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q539
   have q541 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q538 (@RankCircuits.Cash.Proof.azl ℝ q5 q540)
   have q542 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q185 q536 q425 q537 q541
   have q543 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q539 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q544 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q538 q543 q53
   have q545 := RankCircuits.Cash.L.negD _ _ 4 q544 (RankCircuits.Cash.L.packD _ _ q542)
   have q546 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q189) rfl
   have q547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q539) rfl
   let q548 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q539
   have q549 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q546 q547 (@RankCircuits.Cash.Proof.aj ℝ q5 q190 q548)
   have q550 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q549 q545
   have q551 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q190 q548) RankCircuits.Cash.Proof.Kind.eq q550
   have q552 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q189) rfl
   have q553 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨256, 0, 0⟩) (⟨0, 128, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q539) rfl
   let q554 := RankCircuits.Cash.Proof.leaf ⟨256, 0, 0⟩ q189
   let q555 := RankCircuits.Cash.Proof.leaf ⟨0, 128, 0⟩ q539
   have q556 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q552 q553 (@RankCircuits.Cash.Proof.aj ℝ q5 q554 q555)
   let q558 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q42) 1 RankCircuits.Cash.Proof.eps
   let q559 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q558
   let q560 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps
   let q561 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q560
   let q562 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q12 q559) q561
   have q563 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q42
   have q564 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q44
   let q565 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q558
   let q566 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q560
   have q567 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q558 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q568 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q567 (@RankCircuits.Cash.Proof.azr ℝ q5 q12)
   have q569 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q560 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q570 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q12 q559) q561 q565 q566 q12 RankCircuits.Cash.Proof.z q12 q568 q569 (@RankCircuits.Cash.Proof.azr ℝ q5 q12)
   have q571 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q563 q564 q17 q41 (@RankCircuits.Cash.Proof.aj ℝ q5 q565 q566) q570
   have q574 := fun (q572 : RankCircuits.Cash.L.D q10 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q17 (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q10 _ _ q10 q51
     (@RankCircuits.Cash.Proof.azl ℝ _ q10)) (@RankCircuits.Cash.Proof.left1 ℝ _ q12 q15 _ _ q12 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q14 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ q5 q12)) _ _ _ _ q572 q21 q69
     (@RankCircuits.Cash.L.topD ℝ q5 q16) rfl
   have q575 := @RankCircuits.Cash.L.weaken ℝ _ q10 1 3 rfl (RankCircuits.Cash.L.refute _ _ q574)
   have q577 := fun (q557 : RankCircuits.Cash.L.D q562 3) => RankCircuits.Cash.L.orClash _ _ _ _ q571 q575 q557
   have q578 := @RankCircuits.Cash.L.unpackD ℝ q5 q562 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q577)
   have q579 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q560) (@Eq.refl Bool true)
   have q580 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q11) (@Eq.refl Bool true)
   have q581 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q558) rfl
   let q582 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q583 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q580 q581 (@RankCircuits.Cash.Proof.aj ℝ q5 q582 q565)
   have q584 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q582 q565) q566
   have q585 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q583 q579 q584
   have q586 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q434
   have q587 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q430
   let q588 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q434) 1 RankCircuits.Cash.Proof.eps
   have q589 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q588 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q590 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q588 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q591 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q430) 1 RankCircuits.Cash.Proof.eps
   let q592 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q591
   have q593 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q590 (@RankCircuits.Cash.Proof.azr ℝ q5 q592)
   have q594 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q586 q587 q432 q589 q593
   have q595 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q594)
   have q596 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q591) (@Eq.refl Bool true)
   have q597 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 512, 0⟩) (⟨1024, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q588) (@Eq.refl Bool true)
   let q598 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q591
   let q599 := RankCircuits.Cash.Proof.leaf ⟨1024, 0, 0⟩ q588
   have q600 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q596 q597 (@RankCircuits.Cash.Proof.aj ℝ q5 q598 q599)
   have q601 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q578 q585) (RankCircuits.Cash.Proof.heqMul _ _ _ q595 q600) (@RankCircuits.Cash.Proof.both ℝ _ _ q566 q598 q599 _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q582 q565 q598 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q582 q598) (@RankCircuits.Cash.Proof.aj ℝ _ _ q565)) (@RankCircuits.Cash.Proof.ajs ℝ _ q566 q599) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q602 := RankCircuits.Cash.Proof.node q582 q598
   let q603 := RankCircuits.Cash.Proof.node q555 q602
   have q604 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q555 q602) (@RankCircuits.Cash.Proof.aj ℝ q5 q603 q565)
   let q605 := RankCircuits.Cash.Proof.node q603 q565
   have q606 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q604 (@RankCircuits.Cash.Proof.aj ℝ q5 q554 q605)
   have q607 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q554 q605) (RankCircuits.Cash.Proof.node q599 q566)
   have q608 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q606 q607
   have q609 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q551 q556) q601 q608
   have q611 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
   have q612 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl
   have q613 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q23 rfl
   have q614 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
     (⟨6, 0, 0⟩) rfl
   have q615 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
   have q616 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q23 rfl
   have q617 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨3, 0, 0⟩) rfl
   have q618 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q23 rfl
   have q619 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩)
     (⟨2, 0, 0⟩) rfl
   have q620 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q74 q74 q22 q22 q618 q619
   have q621 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q620 q74 q615 q22 q616 q617
   have q622 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q621 q621 q612 q612 q613 q614
   have q623 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q624 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl
   have q625 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨15625, 0, 0⟩) rfl
   have q626 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q23 rfl
   have q627 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q622 q623 q624 q625 q626 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q628 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999⟩) rfl
   have q629 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl
   have q630 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
   have q631 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have q632 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q633 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q632 q631 q53
   have q634 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q611 q627 q628 q629 q630 q633
   have q635 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q23 rfl
   have q636 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
   have q637 := RankCircuits.Cash.L.posScaleD _ _ _ _ q628 q635 q636
   have q638 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
   have q639 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q23 rfl
   have q640 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 1000000) q639
   have q641 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q640 q635
   have q642 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 1000000) q641
   have q643 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q642 q239 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q644 := And.left (And.right (And.right (And.right (eps_small e))))
   have q645 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q643 q644
   have q646 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q237) rfl
   have q647 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q630 q646 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q648 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q629 q647 (RankCircuits.Cash.L.packD _ _ q645)
   have q649 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q650 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q237 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have q651 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q649 q650 q53
   have q652 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q23 rfl
   have q653 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q237) rfl
   have q654 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q652 q653 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q655 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q628 q654 (RankCircuits.Cash.L.negD _ _ _ q651 q648)
   have q656 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have q657 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q237)
   have q658 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q656 q657
   have q659 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
   have q660 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q661 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q660 q659 q53
   have q662 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q661 (@RankCircuits.Cash.Proof.azr ℝ q5 q141)
   have q664 := fun (q610 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q141 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q139 q634 q658 q662 1 _ _ _ (RankCircuits.Cash.L.packD _ _ q157) q637 q655 q610 (@Eq.refl Bool true)
   have q665 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q666 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q665 q661 q53
   have q667 := RankCircuits.Cash.L.negD _ _ _ q666 (RankCircuits.Cash.L.refute _ _ q664)
   have q668 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q131 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))) RankCircuits.Cash.Proof.Kind.ge q667
   have q669 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨999900, 0, 0⟩) rfl
   have q670 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨999900, 0, 0⟩) (⟨0, 999900, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   have q671 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨999900, 0, 0⟩) (⟨0, 5999400, 0⟩) q79 rfl
   have q672 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q673 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨999900, 0, 0⟩) (⟨0, 999900, 0⟩) q672 (@Eq.refl Bool true)
   have q674 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 999900, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 5999400, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q675 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q673 q671 q674
   let q676 := RankCircuits.Cash.Proof.leaf ⟨0, 999900, 0⟩ q130
   have q677 := @RankCircuits.Cash.Proof.aj ℝ q5 q676 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 999900, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 5999400, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q678 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q670 q675 q677
   have q679 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q668 q669 q678
   have q680 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q442
   have q681 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q270 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q682 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q270 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q683 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q442) 1 RankCircuits.Cash.Proof.eps
   let q684 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q683
   have q685 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q682 (@RankCircuits.Cash.Proof.azl ℝ q5 q684)
   have q686 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q266 q680 q444 q681 q685
   have q687 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q683 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q688 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q682 q687 q53
   have q689 := RankCircuits.Cash.L.negD _ _ 4 q688 (RankCircuits.Cash.L.packD _ _ q686)
   have q690 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q270) rfl
   have q691 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q683) rfl
   let q692 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q683
   have q693 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q690 q691 (@RankCircuits.Cash.Proof.aj ℝ q5 q271 q692)
   have q694 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q693 q689
   have q695 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q271 q692) RankCircuits.Cash.Proof.Kind.eq q694
   have q696 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8192, 0, 0⟩) (⟨8192, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q270) rfl
   have q697 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8192, 0, 0⟩) (⟨0, 4096, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q683) rfl
   let q698 := RankCircuits.Cash.Proof.leaf ⟨8192, 0, 0⟩ q270
   let q699 := RankCircuits.Cash.Proof.leaf ⟨0, 4096, 0⟩ q683
   have q700 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q696 q697 (@RankCircuits.Cash.Proof.aj ℝ q5 q698 q699)
   have q701 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q679 (RankCircuits.Cash.Proof.heqMul _ _ _ q695 q700) (@RankCircuits.Cash.Proof.left0 ℝ _ q676 _ _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ q698 q699 q676 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q676 q699) (@RankCircuits.Cash.Proof.aj ℝ _ q698 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q702 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q210 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q703 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q210 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q704 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q93)
   have q705 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q703 q704
   have q706 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q218 q90 q28 q702 q705
   have q707 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q708 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q210) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q93) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q210) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q93) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q703 q707 q53
   have q709 := RankCircuits.Cash.L.negD _ _ 4 q708 (RankCircuits.Cash.L.packD _ _ q706)
   have q710 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q210) rfl
   have q711 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q93) rfl
   let q712 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q93
   have q713 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q710 q711 (@RankCircuits.Cash.Proof.aj ℝ q5 q211 q712)
   have q714 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q713 q709
   have q715 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q211 q712) RankCircuits.Cash.Proof.Kind.eq q714
   have q716 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q210) rfl
   have q717 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q93) rfl
   let q718 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q210
   let q719 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q93
   have q720 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q716 q717 (@RankCircuits.Cash.Proof.aj ℝ q5 q718 q719)
   have q721 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q701 (RankCircuits.Cash.Proof.heqMul _ _ _ q715 q720) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q698 _ q718 q719 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q698 q718) (@RankCircuits.Cash.Proof.aj ℝ _ _ q719) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   let q722 := RankCircuits.Cash.Proof.node q718 q698
   let q723 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q676 q699) q719
   let q724 := RankCircuits.Cash.Proof.node q603 q723
   have q725 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q603 q723) (@RankCircuits.Cash.Proof.aj ℝ q5 q724 q565)
   let q726 := RankCircuits.Cash.Proof.node q554 q722
   let q727 := RankCircuits.Cash.Proof.node q724 q565
   have q728 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q554 q722) q725 (@RankCircuits.Cash.Proof.aj ℝ q5 q726 q727)
   have q729 := @RankCircuits.Cash.Proof.aj ℝ q5 q599 (RankCircuits.Cash.Proof.leaf ⟨0, 999900, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q730 := RankCircuits.Cash.Proof.node q599 (RankCircuits.Cash.Proof.leaf ⟨0, 999900, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q731 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q729 (@RankCircuits.Cash.Proof.aj ℝ q5 q730 q566)
   let q732 := RankCircuits.Cash.Proof.node q730 q566
   have q733 := @RankCircuits.Cash.Proof.aj ℝ q5 q732 (RankCircuits.Cash.Proof.leaf ⟨0, 5999400, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q734 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q731 q733
   have q735 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q726 q727) (RankCircuits.Cash.Proof.node q732 (RankCircuits.Cash.Proof.leaf ⟨0, 5999400, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q736 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q728 q734 q735
   have q737 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q609 q721 q736
   have q738 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q130 (⟨64, 0, 0⟩) (⟨0, 999900, 0⟩) (⟨0, 999836, 0⟩) rfl
   let q739 := RankCircuits.Cash.Proof.leaf ⟨0, 999836, 0⟩ q130
   have q740 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q738 (@RankCircuits.Cash.Proof.aj ℝ q5 q739 q699)
   let q741 := RankCircuits.Cash.Proof.node q739 q699
   have q742 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q740 (@RankCircuits.Cash.Proof.aj ℝ q5 q741 q719)
   let q743 := RankCircuits.Cash.Proof.node q741 q719
   have q744 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q742 (@RankCircuits.Cash.Proof.aj ℝ q5 q603 q743)
   let q745 := RankCircuits.Cash.Proof.node q473 q533
   let q746 := RankCircuits.Cash.Proof.node q603 q743
   have q747 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q744 (@RankCircuits.Cash.Proof.aj ℝ q5 q745 q746)
   let q748 := RankCircuits.Cash.Proof.node q745 q746
   have q749 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q747 (@RankCircuits.Cash.Proof.aj ℝ q5 q748 q565)
   let q750 := RankCircuits.Cash.Proof.node q748 q565
   have q751 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q749 (@RankCircuits.Cash.Proof.aj ℝ q5 q726 q750)
   have q752 := @RankCircuits.Cash.Proof.aj ℝ q5 q525 (RankCircuits.Cash.Proof.leaf ⟨0, 5999400, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q753 := RankCircuits.Cash.Proof.node q525 (RankCircuits.Cash.Proof.leaf ⟨0, 5999400, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q754 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q752 (@RankCircuits.Cash.Proof.aj ℝ q5 q753 q476)
   let q755 := RankCircuits.Cash.Proof.node q753 q476
   have q756 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q754 (@RankCircuits.Cash.Proof.aj ℝ q5 q732 q755)
   let q757 := RankCircuits.Cash.Proof.node q732 q755
   have q758 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q726 q750) q757
   have q759 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q751 q756 q758
   have q760 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q535 q737 q759
   have q761 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q330 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q762 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 50 RankCircuits.Cash.Proof.eps)
   have q763 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q762
   have q764 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q330 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q765 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q762) 1 RankCircuits.Cash.Proof.eps
   let q766 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q765
   have q767 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q764 (@RankCircuits.Cash.Proof.azl ℝ q5 q766)
   have q768 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q336 q763 q36 q761 q767
   have q769 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q765 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q770 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q764 q769 q53
   have q771 := RankCircuits.Cash.L.negD _ _ 4 q770 (RankCircuits.Cash.L.packD _ _ q768)
   have q772 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q330) rfl
   have q773 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q765) rfl
   let q774 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q765
   have q775 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q772 q773 (@RankCircuits.Cash.Proof.aj ℝ q5 q331 q774)
   have q776 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q775 q771
   have q777 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q331 q774) RankCircuits.Cash.Proof.Kind.eq q776
   have q778 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q330) rfl
   have q779 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q765) rfl
   let q780 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q330
   let q781 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q765
   have q782 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q778 q779 (@RankCircuits.Cash.Proof.aj ℝ q5 q780 q781)
   let q783 := RankCircuits.Cash.Proof.node q698 q780
   have q784 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q698 q780) (@RankCircuits.Cash.Proof.aj ℝ q5 q718 q783)
   let q785 := RankCircuits.Cash.Proof.node q718 q783
   have q786 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q784 (@RankCircuits.Cash.Proof.aj ℝ q5 q554 q785)
   let q787 := RankCircuits.Cash.Proof.node q748 q781
   have q788 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q748 q781) (@RankCircuits.Cash.Proof.aj ℝ q5 q787 q565)
   let q789 := RankCircuits.Cash.Proof.node q554 q785
   let q790 := RankCircuits.Cash.Proof.node q787 q565
   have q791 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q786 q788 (@RankCircuits.Cash.Proof.aj ℝ q5 q789 q790)
   have q792 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q789 q790) q757
   have q793 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q791 q792
   have q794 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q760 (RankCircuits.Cash.Proof.heqMul _ _ _ q777 q782) q793
   have q795 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 31250 RankCircuits.Cash.Proof.eps))
   have q796 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 62500 RankCircuits.Cash.Proof.eps))
   let q797 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 31250 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
   have q798 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q797 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q799 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q797 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q800 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 62500 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps
   let q801 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q800
   have q802 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q799 (@RankCircuits.Cash.Proof.azr ℝ q5 q801)
   have q803 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q795 q796 q508 q798 q802
   have q804 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q803)
   have q805 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q800) (@Eq.refl Bool true)
   have q806 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16, 0⟩) (⟨32, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q797) (@Eq.refl Bool true)
   let q807 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 0⟩ q800
   let q808 := RankCircuits.Cash.Proof.leaf ⟨32, 0, 0⟩ q797
   have q809 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q805 q806 (@RankCircuits.Cash.Proof.aj ℝ q5 q807 q808)
   let q811 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q592 q141) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q186)
   have q812 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q591 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q813 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q591) q131 q592 q141 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q812 q142 q53
   have q814 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q186)
   have q815 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q813 q814
   have q816 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q587 q139 q183 q428 (@RankCircuits.Cash.Proof.aj ℝ q5 q592 q141) q815
   have q817 := @RankCircuits.Cash.L.weaken ℝ _ q182 1 3 rfl (RankCircuits.Cash.L.refute _ _ q457)
   have q818 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q186 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q819 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q591 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q820 := @RankCircuits.Cash.Proof.both ℝ _ q592 q141 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q591) q131 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q819 q665 q53
   have q821 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q820 q818 q53
   have q823 := fun (q810 : RankCircuits.Cash.L.D q811 3) => RankCircuits.Cash.L.orClash _ _ _ _ q816 q817 (RankCircuits.Cash.L.negD _ _ _ q821 q810)
   have q824 := @RankCircuits.Cash.L.unpackD ℝ q5 q811 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q823)
   have q825 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q186) rfl
   have q826 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q591) rfl
   have q827 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   let q828 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q591
   let q829 := RankCircuits.Cash.Proof.leaf ⟨512, 0, 0⟩ q130
   have q830 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q826 q827 (@RankCircuits.Cash.Proof.aj ℝ q5 q828 q829)
   let q831 := RankCircuits.Cash.Proof.node q828 q829
   let q832 := RankCircuits.Cash.Proof.leaf ⟨0, 512, 0⟩ q186
   have q833 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q830 q825 (@RankCircuits.Cash.Proof.aj ℝ q5 q831 q832)
   have q834 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q302
   have q835 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q128 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q836 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q128 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q837 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q302) 1 RankCircuits.Cash.Proof.eps
   let q838 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q837
   have q839 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q836 (@RankCircuits.Cash.Proof.azl ℝ q5 q838)
   have q840 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q136 q834 q303 q835 q839
   have q841 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q837 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q842 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q836 q841 q53
   have q843 := RankCircuits.Cash.L.negD _ _ 4 q842 (RankCircuits.Cash.L.packD _ _ q840)
   have q844 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q128) rfl
   have q845 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q837) rfl
   let q846 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q837
   have q847 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q844 q845 (@RankCircuits.Cash.Proof.aj ℝ q5 q129 q846)
   have q848 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q847 q843
   have q849 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q129 q846) RankCircuits.Cash.Proof.Kind.eq q848
   have q850 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨131072, 0, 0⟩) (⟨131072, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q128) rfl
   have q851 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨131072, 0, 0⟩) (⟨0, 65536, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q837) rfl
   let q852 := RankCircuits.Cash.Proof.leaf ⟨131072, 0, 0⟩ q128
   let q853 := RankCircuits.Cash.Proof.leaf ⟨0, 65536, 0⟩ q837
   have q854 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q850 q851 (@RankCircuits.Cash.Proof.aj ℝ q5 q852 q853)
   have q855 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q824 q833) (RankCircuits.Cash.Proof.heqMul _ _ _ q849 q854) (@RankCircuits.Cash.Proof.right1 ℝ _ q852 q853 _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ q831 q832 q853 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q832 q853) (@RankCircuits.Cash.Proof.aj ℝ _ q831 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q852 _))
   have q856 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q765 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q857 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q765 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q858 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q765
   have q859 := @RankCircuits.Cash.Proof.left0 ℝ _ q781 q565 q858 RankCircuits.Cash.Proof.z q565 q857 (@RankCircuits.Cash.Proof.azl ℝ q5 q565)
   have q860 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q763 q563 q38 q856 q859
   have q861 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q558 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q862 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q857 q861 q53
   have q863 := RankCircuits.Cash.L.negD _ _ 4 q862 (RankCircuits.Cash.L.packD _ _ q860)
   have q864 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q765) rfl
   have q865 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q558) rfl
   have q866 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q864 q865 (@RankCircuits.Cash.Proof.aj ℝ _ q766 _)
   have q867 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q866 q863
   have q868 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q766 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q558)) RankCircuits.Cash.Proof.Kind.eq q867
   have q869 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q765) rfl
   have q870 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q558) rfl
   have q871 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q869 q870 (@RankCircuits.Cash.Proof.aj ℝ q5 q858 q559)
   have q872 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q855 (RankCircuits.Cash.Proof.heqMul _ _ _ q868 q871) (@RankCircuits.Cash.Proof.left1 ℝ _ q852 _ _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q831 _ q858 q559 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q831 q858) (@RankCircuits.Cash.Proof.aj ℝ _ _ q559) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q852 _))
   let q873 := RankCircuits.Cash.Proof.node q832 q853
   let q874 := RankCircuits.Cash.Proof.node q873 q559
   let q875 := RankCircuits.Cash.Proof.node q831 q858
   let q876 := RankCircuits.Cash.Proof.node q807 q874
   have q877 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q807 q874) (@RankCircuits.Cash.Proof.aj ℝ q5 q875 q876)
   let q878 := RankCircuits.Cash.Proof.node q875 q876
   have q879 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q877 (@RankCircuits.Cash.Proof.aj ℝ q5 q852 q878)
   have q880 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q852 q878) q808
   have q881 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q879 q880
   have q882 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q804 q809) q872 q881
   have q883 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q296
   let q884 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q296) 1 RankCircuits.Cash.Proof.eps
   have q885 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q884 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q886 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q884 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q887 := @RankCircuits.Cash.Proof.left1 ℝ _ q287 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q884) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q884) RankCircuits.Cash.Proof.z q287 q886 (@RankCircuits.Cash.Proof.azr ℝ q5 q287)
   have q888 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q883 q285 q294 q885 q887
   have q889 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q888)
   have q890 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16384, 0⟩) (⟨0, 16384, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q283) rfl
   have q891 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 16384, 0⟩) (⟨32768, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q884) (@Eq.refl Bool true)
   let q892 := RankCircuits.Cash.Proof.leaf ⟨0, 16384, 0⟩ q283
   let q893 := RankCircuits.Cash.Proof.leaf ⟨32768, 0, 0⟩ q884
   have q894 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q890 q891 (@RankCircuits.Cash.Proof.aj ℝ q5 q892 q893)
   have q895 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q151
   let q896 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q151) 1 RankCircuits.Cash.Proof.eps
   have q897 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q896 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q898 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q896 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q899 := @RankCircuits.Cash.Proof.left1 ℝ _ q140 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q896) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q896) RankCircuits.Cash.Proof.z q140 q898 (@RankCircuits.Cash.Proof.azr ℝ q5 q140)
   have q900 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q895 q135 q149 q897 q899
   have q901 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q900)
   have q902 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 131072, 0⟩) (⟨0, 131072, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q133) rfl
   have q903 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 131072, 0⟩) (⟨262144, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q896) (@Eq.refl Bool true)
   let q904 := RankCircuits.Cash.Proof.leaf ⟨0, 131072, 0⟩ q133
   let q905 := RankCircuits.Cash.Proof.leaf ⟨262144, 0, 0⟩ q896
   have q906 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q902 q903 (@RankCircuits.Cash.Proof.aj ℝ q5 q904 q905)
   have q907 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q889 q894) (RankCircuits.Cash.Proof.heqMul _ _ _ q901 q906) (@RankCircuits.Cash.Proof.both ℝ _ q892 q893 q904 q905 _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q892 q904) (@RankCircuits.Cash.Proof.aj ℝ _ q893 q905) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q908 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q154
   have q909 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q130 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q910 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q130 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q911 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q154) 1 RankCircuits.Cash.Proof.eps
   let q912 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q911
   have q913 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q910 (@RankCircuits.Cash.Proof.azl ℝ q5 q912)
   have q914 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q139 q908 q155 q909 q913
   have q915 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q911 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q916 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q910 q915 q53
   have q917 := RankCircuits.Cash.L.negD _ _ 4 q916 (RankCircuits.Cash.L.packD _ _ q914)
   have q918 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   have q919 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q911) rfl
   have q920 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q918 q919 (@RankCircuits.Cash.Proof.aj ℝ _ q141 _)
   have q921 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q920 q917
   have q922 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q141 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q911)) RankCircuits.Cash.Proof.Kind.eq q921
   have q923 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨524288, 0, 0⟩) (⟨524288, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   have q924 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨524288, 0, 0⟩) (⟨0, 262144, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q911) rfl
   have q925 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q923 q924 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q926 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q907 (RankCircuits.Cash.Proof.heqMul _ _ _ q922 q925) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q927 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q130 (⟨512, 0, 0⟩) (⟨524288, 0, 0⟩) (⟨524800, 0, 0⟩) rfl
   let q928 := RankCircuits.Cash.Proof.leaf ⟨524800, 0, 0⟩ q130
   have q929 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q927 (@RankCircuits.Cash.Proof.aj ℝ q5 q828 q928)
   let q930 := RankCircuits.Cash.Proof.node q828 q928
   have q931 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q929 (@RankCircuits.Cash.Proof.aj ℝ q5 q930 q858)
   let q932 := RankCircuits.Cash.Proof.leaf ⟨0, 262144, 0⟩ q911
   let q933 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q892 q904) q932
   let q934 := RankCircuits.Cash.Proof.node q930 q858
   let q935 := RankCircuits.Cash.Proof.node q876 q933
   have q936 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q931 (@RankCircuits.Cash.Proof.aj ℝ q5 q876 q933) (@RankCircuits.Cash.Proof.aj ℝ q5 q934 q935)
   let q937 := RankCircuits.Cash.Proof.node q934 q935
   have q938 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q936 (@RankCircuits.Cash.Proof.aj ℝ q5 q852 q937)
   let q939 := RankCircuits.Cash.Proof.node q893 q905
   have q940 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q852 q937) (RankCircuits.Cash.Proof.node q808 q939)
   have q941 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q938 (@RankCircuits.Cash.Proof.aj ℝ q5 q808 q939) q940
   have q942 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q882 q926 q941
   have q943 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q591 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
   have q944 := @RankCircuits.Cash.Proof.left1 ℝ _ q582 q598 q828 RankCircuits.Cash.Proof.z q582 q943 (@RankCircuits.Cash.Proof.azr ℝ q5 q582)
   let q945 := RankCircuits.Cash.Proof.node q555 q582
   have q946 := @RankCircuits.Cash.Proof.left1 ℝ _ q555 q602 q828 q582 q945 q944 (@RankCircuits.Cash.Proof.aj ℝ q5 q555 q582)
   have q947 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q130 (⟨0, 999836, 0⟩) (⟨524800, 0, 0⟩) (⟨0, 475036, 0⟩) rfl
   let q948 := RankCircuits.Cash.Proof.leaf ⟨0, 475036, 0⟩ q130
   have q949 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q947 (@RankCircuits.Cash.Proof.aj ℝ q5 q948 q699)
   let q950 := RankCircuits.Cash.Proof.node q948 q699
   have q951 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q949 (@RankCircuits.Cash.Proof.aj ℝ q5 q950 q719)
   let q952 := RankCircuits.Cash.Proof.node q950 q719
   have q953 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q946 q951 (@RankCircuits.Cash.Proof.aj ℝ q5 q945 q952)
   let q954 := RankCircuits.Cash.Proof.node q945 q952
   have q955 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q953 (@RankCircuits.Cash.Proof.aj ℝ q5 q745 q954)
   have q956 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q955 q857 (@RankCircuits.Cash.Proof.azr ℝ _ _)
   have q957 := @RankCircuits.Cash.Proof.right1 ℝ _ q873 q559 q565 RankCircuits.Cash.Proof.z q873 q861 (@RankCircuits.Cash.Proof.azr ℝ q5 q873)
   let q958 := RankCircuits.Cash.Proof.node q807 q873
   have q959 := @RankCircuits.Cash.Proof.right1 ℝ _ q807 q874 q565 q873 q958 q957 (@RankCircuits.Cash.Proof.aj ℝ q5 q807 q873)
   have q960 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q959 (@RankCircuits.Cash.Proof.aj ℝ q5 q958 q933)
   have q961 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q956 q960 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q962 := RankCircuits.Cash.Proof.node q852 q554
   have q963 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q554 q852) (@RankCircuits.Cash.Proof.aj ℝ q5 q962 q785)
   have q964 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q962 q785) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q745 q954) (RankCircuits.Cash.Proof.node q958 q933))
   have q965 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q963 q961 q964
   let q966 := RankCircuits.Cash.Proof.node q525 q893
   have q967 := @RankCircuits.Cash.Proof.aj ℝ q5 q966 (RankCircuits.Cash.Proof.leaf ⟨0, 5999400, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q968 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q525 q893) q967
   let q969 := RankCircuits.Cash.Proof.node q966 (RankCircuits.Cash.Proof.leaf ⟨0, 5999400, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q970 := RankCircuits.Cash.Proof.node q476 q905
   have q971 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q968 (@RankCircuits.Cash.Proof.aj ℝ q5 q476 q905) (@RankCircuits.Cash.Proof.aj ℝ q5 q969 q970)
   have q972 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q808 q732) (RankCircuits.Cash.Proof.node q969 q970)
   have q973 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q732 q808) q971 q972
   have q974 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q965 q973 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q975 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.eq _ _ _ q794 q942 q974
   have q976 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q128 (⟨0, 131072, 0⟩) (⟨131072, 0, 0⟩) rfl
   have q977 := @RankCircuits.Cash.Proof.left1 ℝ _ q123 q176 q852 RankCircuits.Cash.Proof.z q123 q976 (@RankCircuits.Cash.Proof.azr ℝ q5 q123)
   have q978 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q189 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
   have q979 := @RankCircuits.Cash.Proof.both ℝ _ q199 q196 q852 q554 q123 RankCircuits.Cash.Proof.z q123 q977 q978 (@RankCircuits.Cash.Proof.azr ℝ q5 q123)
   have q980 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q210 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q981 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q270 (⟨0, 8192, 0⟩) (⟨8192, 0, 0⟩) rfl
   have q982 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q330 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q983 := @RankCircuits.Cash.Proof.both ℝ _ q277 q362 q698 q780 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q981 q982 q53
   have q984 := @RankCircuits.Cash.Proof.both ℝ _ q258 q367 q718 q783 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q980 q983 q53
   have q985 := @RankCircuits.Cash.Proof.both ℝ _ q202 q368 q962 q785 q123 RankCircuits.Cash.Proof.z q123 q979 q984 (@RankCircuits.Cash.Proof.azr ℝ q5 q123)
   have q986 := @RankCircuits.Cash.Proof.left1 ℝ _ q390 q384 (RankCircuits.Cash.Proof.node q962 q785) q123 (RankCircuits.Cash.Proof.node q390 q123) q985 (@RankCircuits.Cash.Proof.aj ℝ q5 q390 q123)
   have q987 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q93 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q988 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q130 (⟨147456, 0, 0⟩) (⟨0, 475036, 0⟩) (⟨0, 327580, 0⟩) rfl
   let q989 := RankCircuits.Cash.Proof.leaf ⟨0, 327580, 0⟩ q130
   have q990 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q988 (@RankCircuits.Cash.Proof.aj ℝ q5 q989 q699)
   let q991 := RankCircuits.Cash.Proof.node q989 q699
   have q992 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q990 q987 (@RankCircuits.Cash.Proof.azr ℝ q5 q991)
   have q993 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q992 (@RankCircuits.Cash.Proof.aj ℝ q5 q945 q991)
   have q994 := @RankCircuits.Cash.Proof.aj ℝ q5 q745 (RankCircuits.Cash.Proof.node q945 q991)
   have q995 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q993 q994
   have q996 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q186 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
   have q997 := @RankCircuits.Cash.Proof.right0 ℝ _ q832 q853 q197 RankCircuits.Cash.Proof.z q853 q996 (@RankCircuits.Cash.Proof.azl ℝ q5 q853)
   have q998 := @RankCircuits.Cash.Proof.right1 ℝ _ q807 q873 q197 q853 (RankCircuits.Cash.Proof.node q807 q853) q997 (@RankCircuits.Cash.Proof.aj ℝ q5 q807 q853)
   have q999 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q283 (⟨16384, 0, 0⟩) (⟨0, 16384, 0⟩) rfl
   have q1000 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q133 (⟨131072, 0, 0⟩) (⟨0, 131072, 0⟩) rfl
   have q1001 := @RankCircuits.Cash.Proof.both ℝ _ q322 q174 q892 q904 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q999 q1000 q53
   have q1002 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.node q892 q904) q932 q379 RankCircuits.Cash.Proof.z q932 q1001 (@RankCircuits.Cash.Proof.azl ℝ q5 q932)
   have q1003 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q807 q853) q932
   have q1004 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q998 q1002 q1003
   have q1005 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q995 q1004 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1006 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q986 q1005 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1007 := RankCircuits.Cash.Proof.node q124 q566
   have q1008 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q124 q566) (@RankCircuits.Cash.Proof.aj ℝ q5 q730 q1007)
   let q1009 := RankCircuits.Cash.Proof.node q730 q1007
   have q1010 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1008 (@RankCircuits.Cash.Proof.aj ℝ q5 q808 q1009)
   have q1011 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     (⟨0, 24667887527790968274, 17856⟩) (⟨0, 5999400, 0⟩) (⟨0, 24667887634922254074, 17856⟩) rfl
   have q1012 := @RankCircuits.Cash.Proof.aj ℝ q5 q966 (RankCircuits.Cash.Proof.leaf ⟨0, 24667887634922254074, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1013 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1011 q1012
   let q1014 := RankCircuits.Cash.Proof.node q371 q970
   have q1015 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q371 q970) (@RankCircuits.Cash.Proof.aj ℝ q5 q1014 q372)
   let q1016 := RankCircuits.Cash.Proof.node q966 (RankCircuits.Cash.Proof.leaf ⟨0, 24667887634922254074, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   let q1017 := RankCircuits.Cash.Proof.node q1014 q372
   have q1018 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1013 q1015 (@RankCircuits.Cash.Proof.aj ℝ q5 q1016 q1017)
   have q1019 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q808 q1009) (RankCircuits.Cash.Proof.node q1016 q1017)
   have q1020 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1010 q1018 q1019
   have q1021 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1006 q1020 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1022 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q401 q975 q1021
   have q1023 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q2 _ _ _ 1 1 q23) rfl
   have q1024 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q480 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1025 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q2 2 RankCircuits.Cash.Proof.eps)
   have q1026 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1025
   have q1027 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q480 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1028 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1025) 1 RankCircuits.Cash.Proof.eps
   let q1029 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1028
   have q1030 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1027 (@RankCircuits.Cash.Proof.azl ℝ q5 q1029)
   have q1031 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q486 q1026 q1023 q1024 q1030
   have q1032 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1028 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1033 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1027 q1032 q53
   have q1034 := RankCircuits.Cash.L.negD _ _ 4 q1033 (RankCircuits.Cash.L.packD _ _ q1031)
   have q1035 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q480) rfl
   have q1036 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1028) rfl
   have q1037 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1035 q1036 (@RankCircuits.Cash.Proof.aj ℝ _ q481 _)
   have q1038 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q1037 q1034
   have q1039 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q481 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1028)) RankCircuits.Cash.Proof.Kind.eq q1038
   have q1040 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q480) rfl
   have q1041 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1028) rfl
   have q1042 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1040 q1041 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1043 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q438
   have q1044 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q683 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1045 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q683 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1046 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q438) 1 RankCircuits.Cash.Proof.eps
   let q1047 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1046
   have q1048 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1045 (@RankCircuits.Cash.Proof.azl ℝ q5 q1047)
   have q1049 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q680 q1043 q440 q1044 q1048
   have q1050 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1046 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1051 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1045 q1050 q53
   have q1052 := RankCircuits.Cash.L.negD _ _ 4 q1051 (RankCircuits.Cash.L.packD _ _ q1049)
   have q1053 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q683) rfl
   have q1054 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1046) rfl
   have q1055 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1053 q1054 (@RankCircuits.Cash.Proof.aj ℝ _ q684 _)
   have q1056 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q1055 q1052
   have q1057 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q684 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1046)) RankCircuits.Cash.Proof.Kind.eq q1056
   have q1058 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q683) rfl
   have q1059 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4096, 0, 0⟩) (⟨0, 2048, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1046) rfl
   have q1060 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1058 q1059 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1061 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1039 q1042) (RankCircuits.Cash.Proof.heqMul _ _ _ q1057 q1060) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1062 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q404 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1063 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q404 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1064 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q797)
   have q1065 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1063 q1064
   have q1066 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q410 q795 q505 q1062 q1065
   have q1067 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q797 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1068 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q404) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q797) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q404) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q797) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1063 q1067 q53
   have q1069 := RankCircuits.Cash.L.negD _ _ 4 q1068 (RankCircuits.Cash.L.packD _ _ q1066)
   have q1070 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q404) rfl
   have q1071 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q797) rfl
   let q1072 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q797
   have q1073 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1070 q1071 (@RankCircuits.Cash.Proof.aj ℝ q5 q405 q1072)
   have q1074 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q1073 q1069
   have q1075 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q405 q1072) RankCircuits.Cash.Proof.Kind.eq q1074
   have q1076 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q404) rfl
   have q1077 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨64, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q797) rfl
   let q1078 := RankCircuits.Cash.Proof.leaf ⟨64, 0, 0⟩ q404
   let q1079 := RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q797
   have q1080 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1076 q1077 (@RankCircuits.Cash.Proof.aj ℝ q5 q1078 q1079)
   have q1081 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1061 (RankCircuits.Cash.Proof.heqMul _ _ _ q1075 q1080) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1078 q1079 _ _ _
     (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ q1078 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q1078) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1079) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1082 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1046 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1083 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1046 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1084 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q588)
   have q1085 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1083 q1084
   have q1086 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1043 q586 q436 q1082 q1085
   have q1087 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q588 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1088 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1046) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q588) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1046) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q588) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1083 q1087 q53
   have q1089 := RankCircuits.Cash.L.negD _ _ 4 q1088 (RankCircuits.Cash.L.packD _ _ q1086)
   have q1090 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1046) rfl
   have q1091 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q588) rfl
   let q1092 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q588
   have q1093 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1090 q1091 (@RankCircuits.Cash.Proof.aj ℝ q5 q1047 q1092)
   have q1094 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q1093 q1089
   have q1095 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1047 q1092) RankCircuits.Cash.Proof.Kind.eq q1094
   have q1096 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 0⟩) (⟨2048, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1046) rfl
   have q1097 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2048, 0, 0⟩) (⟨0, 1024, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q588) rfl
   let q1098 := RankCircuits.Cash.Proof.leaf ⟨2048, 0, 0⟩ q1046
   let q1099 := RankCircuits.Cash.Proof.leaf ⟨0, 1024, 0⟩ q588
   have q1100 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1096 q1097 (@RankCircuits.Cash.Proof.aj ℝ q5 q1098 q1099)
   have q1101 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 17856⟩) rfl
   have q1102 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q1103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q1102 rfl
   have q1104 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
   have q1105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q1104 (@Eq.refl Bool true)
   have q1106 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩)
     (⟨248776, 0, 0⟩) rfl
   have q1107 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1108 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1106 q1107
   have q1109 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q74 q623 q22 q625 q1103 q1105 q1108 (@Eq.refl Bool true)
   have q1110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q79 rfl
   have q1111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q672 rfl
   have q1112 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1111 q1110 q1112
   have q1114 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q1101 q1113 (RankCircuits.Cash.L.packD _ _ q1109)
   have q1115 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q1114
   have q1116 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨999900, 0, 0⟩) (⟨0, 248751122400, 17856⟩) q79 rfl
   have q1117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999900, 0, 0⟩) (⟨999900, 0, 0⟩) q672 rfl
   have q1118 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨999900, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 248751122400, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1119 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1117 q1116 q1118
   have q1120 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1115 q669 q1119
   let q1122 := RankCircuits.Cash.Proof.node q481 (RankCircuits.Cash.Proof.node q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q1123 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
   have q1124 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q611 q74 q18 q22 q1123 q75
   have q1125 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q13)
   have q1126 := @RankCircuits.Cash.Proof.aj ℝ q5 q481 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1127 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q1128 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   have q1129 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1127 (@RankCircuits.Cash.Proof.azr ℝ q5 q1128)
   have q1130 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q524 q1129 (@RankCircuits.Cash.Proof.azl ℝ q5 q1128)
   have q1131 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q486 q1124 q1125 q19 q1126 q1130
   have q1132 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1133 := @RankCircuits.Cash.Proof.both ℝ _ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1128 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1132 q75 q53
   have q1134 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q527 q1133 q53
   have q1136 := fun (q1121 : RankCircuits.Cash.L.D q1122 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1131 (@RankCircuits.Cash.L.posScaleD ℝ _ q58 _ _ 3 q18 q19 (@RankCircuits.Cash.L.weaken ℝ _ q58 1 3 (@Eq.refl Bool true)
     (RankCircuits.Cash.L.packD _ _ q20))) (RankCircuits.Cash.L.negD _ _ _ q1134 q1121)
   have q1137 := @RankCircuits.Cash.L.unpackD ℝ q5 q1122 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1136)
   have q1138 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q480) rfl
   have q1139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q14) (@Eq.refl Bool true)
   have q1140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q79 rfl
   have q1141 := @RankCircuits.Cash.Proof.aj ℝ q5 q1128 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1142 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1139 q1140 q1141
   have q1143 := @RankCircuits.Cash.Proof.aj ℝ q5 q533 (RankCircuits.Cash.Proof.node q1128 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q1144 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1138 q1142 q1143
   have q1145 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248751122400, 17856⟩)
     (⟨1, 0, 0⟩) (⟨0, 248751104543, 17856⟩) rfl
   have q1146 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨999900, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1128
   let q1147 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨999900, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1128
   have q1148 := @RankCircuits.Cash.Proof.aj ℝ q5 q1147 (RankCircuits.Cash.Proof.leaf ⟨0, 248751104543, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1149 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1146 q1145 q1148
   have q1150 := @RankCircuits.Cash.Proof.aj ℝ q5 q533 (RankCircuits.Cash.Proof.node q1147 (RankCircuits.Cash.Proof.leaf ⟨0, 248751104543, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q1151 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1149 q1150
   have q1152 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1120 (RankCircuits.Cash.Proof.heqMul _ _ _ q1137 q1144) q1151
   let q1153 := RankCircuits.Cash.Proof.node q1099 q1147
   have q1154 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q1099 q1147) (@RankCircuits.Cash.Proof.aj ℝ q5 q1098 q1153)
   let q1155 := RankCircuits.Cash.Proof.node q1098 q1153
   have q1156 := @RankCircuits.Cash.Proof.aj ℝ q5 q1155 (RankCircuits.Cash.Proof.leaf ⟨0, 248751104543, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1157 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1154 q1156
   have q1158 := @RankCircuits.Cash.Proof.aj ℝ q5 q533 (RankCircuits.Cash.Proof.node q1155 (RankCircuits.Cash.Proof.leaf ⟨0, 248751104543, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
   have q1159 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1157 q1158
   have q1160 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1095 q1100) q1152 q1159
   let q1161 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q6 125000 RankCircuits.Cash.Proof.eps)
   have q1162 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q1161
   let q1163 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q1161) 1 RankCircuits.Cash.Proof.eps
   have q1164 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1163 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1165 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1163 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1166 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q113)
   have q1167 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1165 q1166
   have q1168 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1162 q110 q514 q1164 q1167
   have q1169 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1168)
   have q1170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q113) rfl
   have q1171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1163) (@Eq.refl Bool true)
   let q1172 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q113
   let q1173 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q1163
   have q1174 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1170 q1171 (@RankCircuits.Cash.Proof.aj ℝ q5 q1172 q1173)
   let q1176 := RankCircuits.Cash.Proof.node q1029 q561
   have q1177 := @RankCircuits.Cash.Proof.left1 ℝ _ q1029 q561 q566 RankCircuits.Cash.Proof.z q1029 q569 (@RankCircuits.Cash.Proof.azr ℝ q5 q1029)
   have q1182 := fun (q1180 : RankCircuits.Cash.L.D q762 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q36 _ _ _ (RankCircuits.Cash.L.refute _ _ q353) (RankCircuits.Cash.L.refute _ _ q353) q1180 rfl
   have q1184 := fun (q1179 : RankCircuits.Cash.L.D q42 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q1182) (RankCircuits.Cash.L.refute _ _ q1182) q1179 rfl
   have q1186 := fun (q1178 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _ (RankCircuits.Cash.L.refute _ _ q1184) q1178 (RankCircuits.Cash.L.refute _ _ q574) rfl
   have q1187 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2)
   have q1188 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1187 q1023
   have q1189 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1190 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q1189
   have q1191 := @RankCircuits.Cash.Proof.aj ℝ q5 q1025 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
   have q1192 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1188 q1190 q1191
   have q1194 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1195 := @RankCircuits.Cash.Proof.left1 ℝ _ q1025 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43) q44 RankCircuits.Cash.Proof.z q1025 q1194 (@RankCircuits.Cash.Proof.azr ℝ q5 q1025)
   let q1200 := RankCircuits.Cash.Proof.node q1172 q561
   let q1201 := RankCircuits.Cash.Proof.node q1029 q1098
   let q1202 := RankCircuits.Cash.Proof.node q1153 q1200
   have q1203 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1098 q1029) (@RankCircuits.Cash.Proof.aj ℝ q5 q1153 q1200) (@RankCircuits.Cash.Proof.aj ℝ q5 q1201 q1202)
   have q1204 := @RankCircuits.Cash.Proof.ajs ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 248751104543, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1173
   let q1205 := RankCircuits.Cash.Proof.node q1201 q1202
   let q1206 := RankCircuits.Cash.Proof.node q1173 (RankCircuits.Cash.Proof.leaf ⟨0, 248751104543, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1207 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1203 q1204 (@RankCircuits.Cash.Proof.aj ℝ q5 q1205 q1206)
   have q1208 := @RankCircuits.Cash.Proof.aj ℝ q5 q533 (RankCircuits.Cash.Proof.node q1205 q1206)
   have q1209 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1207 q1208
   have q1211 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1028 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1212 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1046 (⟨0, 2048, 0⟩) (⟨2048, 0, 0⟩) rfl
   have q1213 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1211 q1212 q53
   have q1214 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1213 (@RankCircuits.Cash.Proof.azl ℝ q5 q1079)
   have q1215 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1214 (@RankCircuits.Cash.Proof.aj ℝ q5 q1079 q1202)
   let q1216 := RankCircuits.Cash.Proof.node q1079 q1202
   have q1217 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1215 (@RankCircuits.Cash.Proof.aj ℝ q5 q1216 q1206)
   have q1218 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q480 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1219 := RankCircuits.Cash.Proof.node q1078 q481
   have q1220 := @RankCircuits.Cash.Proof.left1 ℝ _ q1078 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q480) q533 q481 q1219 q1218 (@RankCircuits.Cash.Proof.aj ℝ q5 q1078 q481)
   let q1221 := RankCircuits.Cash.Proof.leaf ⟨4096, 0, 0⟩ q683
   have q1222 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1220 (@RankCircuits.Cash.Proof.aj ℝ q5 q1219 q1221)
   have q1223 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1219 q1221) (RankCircuits.Cash.Proof.node q1216 q1206)
   have q1224 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1222 q1217 q1223
   have q1226 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q116 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1227 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q116 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1228 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q116
   have q1229 := @RankCircuits.Cash.Proof.left0 ℝ _ q123 q525 q1228 RankCircuits.Cash.Proof.z q525 q1227 (@RankCircuits.Cash.Proof.azl ℝ q5 q525)
   have q1230 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q112 q485 q518 q1226 q1229
   have q1231 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q483 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1232 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1227 q1231 q53
   have q1233 := RankCircuits.Cash.L.negD _ _ 4 q1232 (RankCircuits.Cash.L.packD _ _ q1230)
   have q1234 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q116) rfl
   have q1235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q483) rfl
   let q1236 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q483
   have q1237 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1234 q1235 (@RankCircuits.Cash.Proof.aj ℝ q5 q117 q1236)
   have q1238 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q1237 q1233
   have q1239 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q117 q1236) RankCircuits.Cash.Proof.Kind.eq q1238
   have q1240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q116) rfl
   have q1241 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q483) rfl
   have q1242 := @RankCircuits.Cash.Proof.mulL ℝ _ q117 q1236 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) q1228 q484 (RankCircuits.Cash.Proof.node q1228 q484) q1240 q1241
     (@RankCircuits.Cash.Proof.aj ℝ q5 q1228 q484)
   let q1244 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q299) 1 RankCircuits.Cash.Proof.eps
   let q1245 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q141 q838) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q1244)
   have q1246 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q299
   have q1247 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q837 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1248 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q142 q1247 q53
   let q1249 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1244
   have q1250 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1248 (@RankCircuits.Cash.Proof.azl ℝ q5 q1249)
   have q1251 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q834 q139 q1246 q300 (@RankCircuits.Cash.Proof.ajs ℝ q5 q838 q141) q1250
   have q1252 := @RankCircuits.Cash.L.weaken ℝ _ q299 1 3 rfl (RankCircuits.Cash.L.refute _ _ q307)
   have q1254 := fun (q1243 : RankCircuits.Cash.L.D q1245 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1251 q1252 (@RankCircuits.Cash.L.negD ℝ _ q1245 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q1249 _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q141 q838 q131 _ _ _ _ q665 q841 q53) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1244 _ _ (@Eq.refl Bool true)) q53) q1243)
   have q1255 := @RankCircuits.Cash.L.unpackD ℝ q5 q1245 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1254)
   have q1256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨65536, 0, 0⟩) (⟨0, 65536, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1244) rfl
   have q1257 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨65536, 0, 0⟩) (⟨65536, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   have q1258 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨65536, 0, 0⟩) (⟨65536, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q837) rfl
   have q1259 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1257 q1258 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1260 := RankCircuits.Cash.Proof.leaf ⟨65536, 0, 0⟩ q837
   have q1261 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨65536, 0, 0⟩ q130) q1260) (RankCircuits.Cash.Proof.leaf ⟨0, 65536, 0⟩ q1244)
   have q1262 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1259 q1256 q1261
   have q1263 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q800 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1264 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q800 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1265 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1163)
   have q1266 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1264 q1265
   have q1267 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q796 q1162 q511 q1263 q1266
   have q1268 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1163 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1269 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q800) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q1163) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q800) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q1163) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1264 q1268 q53
   have q1270 := RankCircuits.Cash.L.negD _ _ 4 q1269 (RankCircuits.Cash.L.packD _ _ q1267)
   have q1271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q800) rfl
   have q1272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1163) rfl
   let q1273 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q1163
   have q1274 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1271 q1272 (@RankCircuits.Cash.Proof.aj ℝ q5 q801 q1273)
   have q1275 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q1274 q1270
   have q1276 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q801 q1273) RankCircuits.Cash.Proof.Kind.eq q1275
   have q1277 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q800) rfl
   have q1278 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1163) rfl
   let q1279 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 0⟩ q800
   let q1280 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q1163
   have q1281 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1277 q1278 (@RankCircuits.Cash.Proof.aj ℝ q5 q1279 q1280)
   have q1282 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q1244 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1283 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1244 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1284 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q884)
   have q1285 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1283 q1284
   have q1286 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q1246 q883 q297 q1282 q1285
   have q1287 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q884 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1288 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q1244) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q884) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q1244) (RankCircuits.Cash.Proof.leaf
     ⟨0, 1, 0⟩ q884) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1283 q1287 q53
   have q1289 := RankCircuits.Cash.L.negD _ _ 4 q1288 (RankCircuits.Cash.L.packD _ _ q1286)
   have q1290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1244) rfl
   have q1291 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q884) rfl
   let q1292 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q884
   have q1293 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1290 q1291 (@RankCircuits.Cash.Proof.aj ℝ q5 q1249 q1292)
   have q1294 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q1293 q1289
   have q1295 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q1249 q1292) RankCircuits.Cash.Proof.Kind.eq q1294
   have q1296 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨65536, 0, 0⟩) (⟨65536, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q1244) rfl
   have q1297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨65536, 0, 0⟩) (⟨0, 32768, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q884) rfl
   let q1298 := RankCircuits.Cash.Proof.leaf ⟨0, 32768, 0⟩ q884
   have q1299 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨65536, 0, 0⟩ q1244) q1298
   have q1300 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1296 q1297 q1299
   have q1301 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1276 q1281) (RankCircuits.Cash.Proof.heqMul _ _ _ q1295 q1300) (@RankCircuits.Cash.Proof.left1 ℝ _ q1279 q1280 _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ _ q1298 q1280 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1280 q1298) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1279 _))
   have q1302 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1255 q1262) q1301 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1279 _ _ _ _
     (@RankCircuits.Cash.Proof.left1 ℝ _ _ q1260 q1279 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q1260 q1279) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q1244 _ _
     (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1303 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1239 q1242) q1302 (@RankCircuits.Cash.Proof.both ℝ _ q1228 q484 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1228 _)
     (@RankCircuits.Cash.Proof.aj ℝ _ q484 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1304 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
   have q1305 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q1306 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1307 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1305 q1306
   have q1308 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q74 q1307)
   have q1309 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1305 q1127 q53
   have q1310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q23 rfl
   have q1311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q79 rfl
   have q1312 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1310 q1311 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1313 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q1304 q1312 (RankCircuits.Cash.L.negD _ _ 1 q1309 q1308)
   have q1314 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
     (⟨50000000, 0, 34657358⟩) rfl
   have q1315 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q649 q1314 q53
   have q1316 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre
     (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q1315 q1313)
   have q1317 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨854923846156217828325112503, 0, 892849999999⟩) (⟨0, 854923846156217828325112503, 892849999999⟩) q23 rfl
   have q1318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨854923846156217828325112503, 0, 892849999999⟩) (⟨24667887883673358617, 0, 17856⟩) q79 rfl
   have q1319 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1317 q1318 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1320 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1316 q84 q1319
   have q1321 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q1303 q1320 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q1228 _ _ _ _
     (@RankCircuits.Cash.Proof.ajs ℝ _ q1228 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1322 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q142 q223 q53
   have q1323 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q6))
   have q1324 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q131 q213 _ (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q141 q131 q138 q665)
     (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q222 q213 q219 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q212 _ _ (@Eq.refl Bool true))) (@RankCircuits.Cash.Proof.aj ℝ _ q131 q213)) q1323
   have q1325 := RankCircuits.Cash.L.negD _ _ 4 q1322 (RankCircuits.Cash.L.packD _ _ q1324)
   have q1326 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q141 q222) RankCircuits.Cash.Proof.Kind.eq q1325
   have q1327 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 100, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   have q1328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 100, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q212) rfl
   have q1329 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1327 q1328 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1330 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q539 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1331 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q539 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1332 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q539) q413 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q539) RankCircuits.Cash.Proof.z q413 q1331 (@RankCircuits.Cash.Proof.azl ℝ q5 q413)
   have q1333 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q536 q409 q421 q1330 q1332
   have q1334 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q407 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1335 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1331 q1334 q53
   have q1336 := RankCircuits.Cash.L.negD _ _ 4 q1335 (RankCircuits.Cash.L.packD _ _ q1333)
   have q1337 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q539) rfl
   have q1338 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q407) rfl
   have q1339 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1337 q1338 (@RankCircuits.Cash.Proof.aj ℝ _ q540 _)
   have q1340 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q1339 q1336
   have q1341 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q540 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q407)) RankCircuits.Cash.Proof.Kind.eq q1340
   have q1342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q539) rfl
   have q1343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨128, 0, 0⟩) (⟨0, 64, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q407) rfl
   have q1344 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1342 q1343 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1346 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q141 q912) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q896)
   have q1347 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q911 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1348 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q142 q1347 q53
   have q1349 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q896)
   have q1350 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1348 q1349
   have q1351 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q908 q139 q895 q152 (@RankCircuits.Cash.Proof.ajs ℝ q5 q912 q141) q1350
   have q1352 := @RankCircuits.Cash.L.weaken ℝ _ q151 1 3 rfl (RankCircuits.Cash.L.refute _ _ q161)
   have q1354 := fun (q1345 : RankCircuits.Cash.L.D q1346 3) => RankCircuits.Cash.L.orClash _ _ _ _ q1351 q1352 (@RankCircuits.Cash.L.negD ℝ _ q1346 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@RankCircuits.Cash.Proof.both ℝ _ q141 q912 q131 _ _ _ _ q665 q915 q53) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q896 _ _ (@Eq.refl Bool true)) q53) q1345)
   have q1355 := @RankCircuits.Cash.L.unpackD ℝ q5 q1346 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q1354)
   have q1356 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨262144, 0, 0⟩) (⟨0, 262144, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q896) rfl
   have q1357 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨262144, 0, 0⟩) (⟨262144, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q130) rfl
   have q1358 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨262144, 0, 0⟩) (⟨262144, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q911) rfl
   have q1359 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1357 q1358 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   let q1360 := RankCircuits.Cash.Proof.leaf ⟨262144, 0, 0⟩ q911
   let q1361 := RankCircuits.Cash.Proof.leaf ⟨0, 262144, 0⟩ q896
   have q1362 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨262144, 0, 0⟩ q130) q1360) q1361
   have q1363 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1359 q1356 q1362
   have q1364 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1341 q1344) (RankCircuits.Cash.Proof.heqMul _ _ _ q1355 q1363) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q1361 _ _ _
     (@RankCircuits.Cash.Proof.right0 ℝ _ _ q1360 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1360)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1361) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q1365 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q130 (⟨0, 100, 0⟩) (⟨262144, 0, 0⟩) (⟨262044, 0, 0⟩) rfl
   let q1366 := RankCircuits.Cash.Proof.leaf ⟨128, 0, 0⟩ q539
   let q1367 := RankCircuits.Cash.Proof.leaf ⟨262044, 0, 0⟩ q130
   have q1368 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1365 (@RankCircuits.Cash.Proof.aj ℝ q5 q1366 q1367)
   let q1369 := RankCircuits.Cash.Proof.node q1366 q1367
   have q1370 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1368 (@RankCircuits.Cash.Proof.aj ℝ q5 q1369 q1360)
   let q1371 := RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ q212
   let q1372 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q407) q1361
   let q1373 := RankCircuits.Cash.Proof.node q1369 q1360
   have q1374 := @RankCircuits.Cash.Proof.aj ℝ q5 q1373 (RankCircuits.Cash.Proof.node q1371 q1372)
   have q1375 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1370 (@RankCircuits.Cash.Proof.aj ℝ q5 q1371 q1372) q1374
   have q1376 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1326 q1329) q1364 q1375
   have q1377 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q96 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1378 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q96 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1379 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q96) q337 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q96) RankCircuits.Cash.Proof.z q337 q1378 (@RankCircuits.Cash.Proof.azl ℝ q5 q337)
   have q1380 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q92 q335 q32 q1377 q1379
   have q1381 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q333 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1382 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1378 q1381 q53
   have q1383 := RankCircuits.Cash.L.negD _ _ 4 q1382 (RankCircuits.Cash.L.packD _ _ q1380)
   have q1384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q96) rfl
   have q1385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q333) rfl
   let q1386 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q333
   have q1387 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1384 q1385 (@RankCircuits.Cash.Proof.aj ℝ q5 q97 q1386)
   have q1388 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q1387 q1383
   have q1389 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q97 q1386) RankCircuits.Cash.Proof.Kind.eq q1388
   have q1390 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q96) rfl
   have q1391 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q333) rfl
   let q1392 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q96
   let q1393 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q333
   have q1394 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1390 q1391 (@RankCircuits.Cash.Proof.aj ℝ q5 q1392 q1393)
   have q1395 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q212 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1396 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q212 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1397 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q212) q221 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q212) RankCircuits.Cash.Proof.z q221 q1396 (@RankCircuits.Cash.Proof.azl ℝ q5 q221)
   have q1398 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q220 q217 q24 q1395 q1397
   have q1399 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1400 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1396 q1399 q53
   have q1401 := RankCircuits.Cash.L.negD _ _ 4 q1400 (RankCircuits.Cash.L.packD _ _ q1398)
   have q1402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q212) rfl
   have q1403 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q215) rfl
   have q1404 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1402 q1403 (@RankCircuits.Cash.Proof.aj ℝ _ q222 _)
   have q1405 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q18 q1404 q1401
   have q1406 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q222 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q215)) RankCircuits.Cash.Proof.Kind.eq q1405
   have q1407 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q212) rfl
   have q1408 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨64, 0, 0⟩) (⟨0, 32, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q215) rfl
   have q1409 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1407 q1408 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1410 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1389 q1394) (RankCircuits.Cash.Proof.heqMul _ _ _ q1406 q1409) (@RankCircuits.Cash.Proof.left1 ℝ _ q1392 q1393 _ _ _
     (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ q1393 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q1393 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q1392 _))
   have q1411 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q212 (⟨0, 100, 0⟩) (⟨64, 0, 0⟩) (⟨0, 36, 0⟩) rfl
   let q1412 := RankCircuits.Cash.Proof.leaf ⟨0, 36, 0⟩ q212
   have q1413 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1411 (@RankCircuits.Cash.Proof.aj ℝ q5 q1412 q1372)
   let q1414 := RankCircuits.Cash.Proof.node q1412 q1372
   let q1415 := RankCircuits.Cash.Proof.node q1393 (RankCircuits.Cash.Proof.leaf ⟨0, 32, 0⟩ q215)
   have q1416 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1413 (@RankCircuits.Cash.Proof.aj ℝ q5 q1414 q1415)
   let q1417 := RankCircuits.Cash.Proof.node q1414 q1415
   have q1418 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1392 q1373) q1417
   have q1419 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1373 q1392) q1416 q1418
   have q1420 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q1376 q1410 q1419
   have q1421 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 854923846156217828325112503, 892849999999⟩ RankCircuits.Cash.Proof.eps) q1392
   let q1422 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 854923846156217828325112503, 892849999999⟩ RankCircuits.Cash.Proof.eps) q1392
   have q1423 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1421 (@RankCircuits.Cash.Proof.aj ℝ q5 q1422 q1228)
   have q1424 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q130 (⟨65536, 0, 0⟩) (⟨262044, 0, 0⟩) (⟨327580, 0, 0⟩) rfl
   let q1425 := RankCircuits.Cash.Proof.leaf ⟨327580, 0, 0⟩ q130
   have q1426 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1424 (@RankCircuits.Cash.Proof.aj ℝ q5 q1366 q1425)
   let q1427 := RankCircuits.Cash.Proof.node q1279 q1260
   let q1428 := RankCircuits.Cash.Proof.node q1366 q1425
   let q1429 := RankCircuits.Cash.Proof.node q1427 q1360
   have q1430 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1426 (@RankCircuits.Cash.Proof.aj ℝ q5 q1427 q1360) (@RankCircuits.Cash.Proof.aj ℝ q5 q1428 q1429)
   let q1431 := RankCircuits.Cash.Proof.node q1422 q1228
   let q1432 := RankCircuits.Cash.Proof.node q1428 q1429
   have q1433 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1423 q1430 (@RankCircuits.Cash.Proof.aj ℝ q5 q1431 q1432)
   let q1434 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q484 (RankCircuits.Cash.Proof.node q1280 q1298)) (RankCircuits.Cash.Proof.leaf ⟨24667887883673358617, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
     (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1435 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q1431 q1432) (RankCircuits.Cash.Proof.node q1434 q1417)
   have q1436 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1433 (@RankCircuits.Cash.Proof.aj ℝ q5 q1434 q1417) q1435
   have q1437 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1321 q1420 q1436
   let q1438 := RankCircuits.Cash.Proof.node q1425 q1221
   have q1439 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q1221 q1425) (@RankCircuits.Cash.Proof.aj ℝ q5 q1366 q1438)
   let q1440 := RankCircuits.Cash.Proof.node q1366 q1438
   have q1441 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1439 (@RankCircuits.Cash.Proof.aj ℝ q5 q1219 q1440)
   let q1442 := RankCircuits.Cash.Proof.node q1219 q1440
   have q1443 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1441 (@RankCircuits.Cash.Proof.aj ℝ q5 q1442 q1429)
   have q1444 := @RankCircuits.Cash.Proof.aj ℝ q5 q1431 (RankCircuits.Cash.Proof.node q1442 q1429)
   have q1445 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1443 q1444
   have q1446 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248751104543, 17856⟩)
     (⟨24667887883673358617, 0, 17856⟩) (⟨24667887634922254074, 0, 17856⟩) rfl
   have q1447 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q1163 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q1448 := @RankCircuits.Cash.Proof.right0 ℝ _ q1280 q1298 q1173 RankCircuits.Cash.Proof.z q1298 q1447 (@RankCircuits.Cash.Proof.azl ℝ q5 q1298)
   let q1449 := RankCircuits.Cash.Proof.node q484 q1298
   have q1450 := @RankCircuits.Cash.Proof.right1 ℝ _ q484 (RankCircuits.Cash.Proof.node q1280 q1298) q1173 q1298 q1449 q1448 (@RankCircuits.Cash.Proof.aj ℝ q5 q484 q1298)
   have q1451 := @RankCircuits.Cash.Proof.aj ℝ q5 q1449 (RankCircuits.Cash.Proof.leaf ⟨24667887634922254074, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1452 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1450 q1446 q1451
   let q1453 := RankCircuits.Cash.Proof.node q1449 (RankCircuits.Cash.Proof.leaf ⟨24667887634922254074, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
   have q1454 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1452 (@RankCircuits.Cash.Proof.aj ℝ q5 q1453 q1417)
   have q1455 := @RankCircuits.Cash.Proof.aj ℝ q5 q1216 (RankCircuits.Cash.Proof.node q1453 q1417)
   have q1456 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1454 q1455
   have q1457 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1445 q1456 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
   have q1459 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨854923846156217828325112503, 0, 892849999999⟩) (⟨0, 854923846156217828325112503, 892849999999⟩) rfl
   have q1460 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q96 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q1461 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨854923846156217828325112503, 0, 892849999999⟩ RankCircuits.Cash.Proof.eps) q103 (RankCircuits.Cash.Proof.leaf
     ⟨0, 854923846156217828325112503, 892849999999⟩ RankCircuits.Cash.Proof.eps) q1392 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1459 q1460 q53
   have q1462 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1461 q1227 q53
   have q1463 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q404 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
   have q1464 := @RankCircuits.Cash.Proof.both ℝ _ q473 q533 q1078 q481 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1463 q524 q53
   have q1465 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q539 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
   have q1466 := @RankCircuits.Cash.Proof.left0 ℝ _ q555 q582 q1366 RankCircuits.Cash.Proof.z q582 q1465 (@RankCircuits.Cash.Proof.azl ℝ q5 q582)
   have q1467 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q130 (⟨0, 327580, 0⟩) (⟨327580, 0, 0⟩) rfl
   have q1468 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q683 (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
   have q1469 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1467 q1468 q53
   have q1470 := @RankCircuits.Cash.Proof.both ℝ _ q945 q991 q1366 q1438 q582 RankCircuits.Cash.Proof.z q582 q1466 q1469 (@RankCircuits.Cash.Proof.azr ℝ q5 q582)
   have q1471 := @RankCircuits.Cash.Proof.both ℝ _ q745 (RankCircuits.Cash.Proof.node q945 q991) q1219 q1440 RankCircuits.Cash.Proof.z q582 q582 q1464 q1470 (@RankCircuits.Cash.Proof.azl ℝ q5 q582)
   have q1472 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q800 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q1473 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q837 (⟨0, 65536, 0⟩) (⟨65536, 0, 0⟩) rfl
   have q1474 := @RankCircuits.Cash.Proof.both ℝ _ q807 q853 q1279 q1260 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1472 q1473 q53
   have q1475 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q911 (⟨0, 262144, 0⟩) (⟨262144, 0, 0⟩) rfl
   have q1476 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q807 q853) q932 q1427 q1360 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1474 q1475 q53
   have q1477 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1471 q1476 (@RankCircuits.Cash.Proof.azr ℝ q5 q582)
   have q1478 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q390 q123) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q745 (RankCircuits.Cash.Proof.node q945 q991)) (RankCircuits.Cash.Proof.node
     (RankCircuits.Cash.Proof.node q807 q853) q932)) q1431 (RankCircuits.Cash.Proof.node q1442 q1429) RankCircuits.Cash.Proof.z q582 q582 q1462 q1477 (@RankCircuits.Cash.Proof.azl ℝ q5 q582)
   have q1479 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q797 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q1480 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q113 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q1481 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q560 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1482 := @RankCircuits.Cash.Proof.both ℝ _ q124 q566 q1172 q561 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1480 q1481 q53
   have q1483 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q588 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
   have q1484 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨15625, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 999900, 0⟩)
     (⟨999900, 0, 0⟩) rfl
   have q1485 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q1484 (@RankCircuits.Cash.Proof.azl ℝ q5 q1128)
   have q1486 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1483 q1485 (@RankCircuits.Cash.Proof.azl ℝ q5 q1128)
   have q1487 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1486 q1482 (@RankCircuits.Cash.Proof.azr ℝ q5 q1128)
   have q1488 := @RankCircuits.Cash.Proof.both ℝ _ q808 q1009 q1079 q1202 RankCircuits.Cash.Proof.z q1128 q1128 q1479 q1487 (@RankCircuits.Cash.Proof.azl ℝ q5 q1128)
   have q1489 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q212 (⟨36, 0, 0⟩) (⟨0, 36, 0⟩) rfl
   have q1490 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q407 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
   have q1491 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q896 (⟨262144, 0, 0⟩) (⟨0, 262144, 0⟩) rfl
   have q1492 := @RankCircuits.Cash.Proof.both ℝ _ q476 q905 (RankCircuits.Cash.Proof.leaf ⟨0, 64, 0⟩ q407) q1361 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1490 q1491 q53
   have q1493 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1489 q1492 q53
   have q1494 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q333 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have q1495 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q215 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q1496 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1494 q1495 q53
   have q1497 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1493 q1496 q53
   have q1498 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q884 (⟨32768, 0, 0⟩) (⟨0, 32768, 0⟩) rfl
   have q1499 := @RankCircuits.Cash.Proof.both ℝ _ q525 q893 q484 q1298 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1231 q1498 q53
   have q1500 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
     (⟨0, 24667887634922254074, 17856⟩) (⟨24667887634922254074, 0, 17856⟩) rfl
   have q1501 := @RankCircuits.Cash.Proof.both ℝ _ q966 (RankCircuits.Cash.Proof.leaf ⟨0, 24667887634922254074, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1449 (RankCircuits.Cash.Proof.leaf ⟨24667887634922254074, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
     ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1499 q1500 q53
   have q1502 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1501 q1497 q53
   have q1503 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1488 q1502 (@RankCircuits.Cash.Proof.azr ℝ q5 q1128)
   have q1504 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1478 q1503 (@RankCircuits.Cash.Proof.aj ℝ q5 q582 q1128)
   have q1506 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1507 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1506 q1132 q53
   have q1509 := fun (q1 : (¬q2 ^ 2 ≤ q3 :)) => have q1193 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q1192 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q1197 := (fun
     (q1175 : RankCircuits.Cash.L.D q1176 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q1026 q564 q1195 q1177 _ _ 1 _ (@RankCircuits.Cash.L.topD ℝ q5 q1025) (RankCircuits.Cash.L.refute _ _ q1186)
     (RankCircuits.Cash.L.packD _ _ q1193) q1175 (@Eq.refl Bool true) :); have q1198 := (@RankCircuits.Cash.L.unpackD ℝ q5 q1176 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q1197) :);
     have q1199 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1169 q1174) q1198 (@RankCircuits.Cash.Proof.left0 ℝ _ q1172 q1173 q1176 _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q1029 q561 q1172 _ _
     (@RankCircuits.Cash.Proof.aj ℝ _ q1172 q561) (@RankCircuits.Cash.Proof.aj ℝ _ q1029 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q1173)) :);
     have q1210 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1160 q1199 q1209 :);
     have q1225 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q1081 q1210 q1224 :);
     have q1458 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1225 q1437 q1457 :);
     have q1505 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1022 q1458 q1504 :);
     have q1508 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q72 q1505 q1507 :); (RankCircuits.Cash.Proof.hfalse q1508 :)
   exact Classical.byContradiction q1509)

theorem bound (k : T.Key) (i) : |T.center k i| + T.side i/2 ≤ U e := by
  simpa [center,side] using abs_knot_add (double_pos e) (k i)

theorem center_le (k : T.Key) (i) : |T.center k i| ≤ U e := by
  linarith [T.bound k i, T.side_pos i]

/-- Source tiles, widths about destination widths divided by `1+t`. -/
def tile (k : T.Key) := Sector.ofRect (T.center k) T.side T.side_pos

open Set MeasureTheory

theorem cover :
    (source e : Set (Slope (I e))) ⊆ ⋃ k, (T.tile k : Set (Slope (I e))) := by
  intro x hx
  choose k hk using fun i => knot_cover (double_pos e) (T.n_pos i)
    (x := x i) (by simpa using hx i)
  exact mem_iUnion.mpr ⟨k,hk⟩

theorem tiles_lower : (source e).mass ≤ ∑ k, (T.tile k).mass :=
  (measureReal_mono T.cover).trans (measureReal_iUnion_fintype_le _)

theorem apart : Pairwise (Function.onFun Disjoint
    (fun k => interior (T.tile k : Set (Slope (I e))))) := by
  intro k j h
  rw [Function.onFun,Set.disjoint_left]
  intro x hx hy
  apply h
  have hx' : x ∈ interior (rect (T.center k) T.side) := hx
  funext i
  exact knot_unique (rect_interior.mp hx' i) (interior_subset hy i)

theorem tiles_upper : (∑ k, (T.tile k).mass) ≤ 1 := by
  have mass_int (K : Sector (I e)) :
      K.mass = (angular _).real (interior (K : Set (Slope (I e)))) := by
    rw [Sector.mass,measureReal_def,measureReal_def,
      measure_interior_of_null_frontier (angular_frontier K.convex)]
  simp_rw [mass_int]
  rw [← measureReal_iUnion_fintype T.apart (fun _ => isOpen_interior.measurableSet)]
  exact measureReal_le_one

end Target
end Huge
end OAI.NumberTheory.EllipticRank.Apex
